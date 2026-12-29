/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Vtopology/CoveringExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.FiniteTypeModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.UniverseTransport
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeSystem
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Specialization
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Relative
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.MvPolynomial.MaximalIdeal
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Locus
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization

/-!
# Descent of standard coverings along affine inverse limits

A finite standard covering of an affine inverse limit of affine schemes descends to a standard
covering at a finite stage. This applies to the Zariski, étale, smooth, syntomic and fppf
topologies.

## Main results

* `AlgebraicGeometry.exists_standardEtaleCovering_of_isLimit` descends a standard étale
  covering.
* `AlgebraicGeometry.exists_standardFppfCovering_of_isLimit` descends a standard fppf covering.

## Implementation notes

The indexing category for descent is essentially small relative to the scheme universe,
expressing the set-sized inverse systems of the source. Each covering is descended member by
member: a model of each member is found over some stage by a filtered-colimit argument on rings
of sections, the finitely many stages are refined to a common one, and the surjectivity of the
descended family is recovered from the fact that the basic opens of the chosen sections already
span at that stage.

## References

* [Stacks Project, Tag 049N](https://stacks.math.columbia.edu/tag/049N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe w v u

namespace AlgebraicGeometry

private lemma exists_common_predecessor_of_finite
    {I : Type v} [Category.{v} I] [IsCofiltered I] {J : Type w} [Finite J]
    (i : J → I) : ∃ (k : I), Nonempty (∀ j : J, k ⟶ i j) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  exact ⟨k, ⟨fun j => (hk (X := i j) (by simp)).some⟩⟩

private lemma exists_equal_section_stage
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) (s t : Γ(D.obj i, ⊤))
    (h : (c.π.app i).appTop s = (c.π.app i).appTop t) :
    ∃ (j : I) (g : j ⟶ i), (D.map g).appTop s = (D.map g).appTop t := by
  let X : Over (D.obj i) := Over.mk (𝟙 _)
  let Y : Over (D.obj i) := Over.mk (AffineSpace (PUnit.{u + 1}) (D.obj i) ↘ D.obj i)
  have hfst {q : Scheme.{u}} (p : q ⟶ D.obj i) :
      pullback.fst X.hom p = pullback.snd X.hom p ≫ p := by
    simpa [X] using (pullback.condition (f := X.hom) (g := p))
  let f (s : Γ(D.obj i, ⊤)) : X ⟶ Y :=
    Over.homMk (AffineSpace.homOfVector (𝟙 (D.obj i)) (fun _ : PUnit.{u + 1} => s))
      (AffineSpace.homOfVector_over _ _)
  have hf (q : Scheme.{u}) (p : q ⟶ D.obj i)
      (hp : p.appTop s = p.appTop t) :
      (Over.pullback p).map (f s) = (Over.pullback p).map (f t) := by
    ext1
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, pullback.lift_fst]
      rw [hfst p]
      apply AffineSpace.hom_ext
      · simp [f, Category.assoc]
      · intro k
        change (pullback.snd X.hom p).appTop (p.appTop
          ((AffineSpace.homOfVector (𝟙 (D.obj i)) (fun _ : PUnit.{u + 1} => s)).appTop _)) =
          (pullback.snd X.hom p).appTop (p.appTop
          ((AffineSpace.homOfVector (𝟙 (D.obj i)) (fun _ : PUnit.{u + 1} => t)).appTop _))
        simp only [AffineSpace.homOfVector_appTop_coord, hp]
    · simp only [Over.pullback_map_left, pullback.lift_snd]
  obtain ⟨j, g, hg⟩ := eventually_eq_of_baseChange_eq D c hc i X Y
    (by dsimp [X]; exact ⟨inferInstance, inferInstance, inferInstance⟩)
    (by dsimp [Y]; exact ⟨inferInstance, inferInstance, inferInstance⟩) (f s) (f t)
    (hf _ _ h)
  refine ⟨j, g, ?_⟩
  have he := congrArg (fun k => k.left ≫ pullback.fst Y.hom (D.map g)) hg
  simp only [Over.pullback_map_left, pullback.lift_fst] at he
  rw [hfst, Category.assoc, Category.assoc] at he
  have : IsIso (pullback.snd X.hom (D.map g)) := by dsimp [X]; infer_instance
  have he' := (cancel_epi (pullback.snd X.hom (D.map g))).mp he
  have he'' := congrArg (fun k => k.appTop (AffineSpace.coord (D.obj i) PUnit.unit)) he'
  change (D.map g).appTop ((f s).left.appTop _) =
    (D.map g).appTop ((f t).left.appTop _) at he''
  have hs : (f s).left.appTop (AffineSpace.coord (D.obj i) PUnit.unit) = s :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have ht : (f t).left.appTop (AffineSpace.coord (D.obj i) PUnit.unit) = t :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  rwa [hs, ht] at he''

private lemma ring_colimit_surjective
    {J : Type v} [Category.{v} J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c) :
    ∀ x : c.pt, ∃ i y, c.ι.app i y = x := by
  classical
  have hcommon {x y : c.pt} (hx : ∃ i a, (c.ι.app i).hom a = x)
      (hy : ∃ i b, (c.ι.app i).hom b = y) :
      ∃ k a b, (c.ι.app k).hom a = x ∧ (c.ι.app k).hom b = y := by
    obtain ⟨i, a, rfl⟩ := hx
    obtain ⟨j, b, rfl⟩ := hy
    obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists {i, j}
    obtain ⟨hik⟩ := hk (X := i) (by simp)
    obtain ⟨hjk⟩ := hk (X := j) (by simp)
    exact ⟨k, F.map hik a, F.map hjk b,
      congrArg (fun h : CommRingCat.Hom (F.obj i) c.pt => h.hom a) (c.w hik),
      congrArg (fun h : CommRingCat.Hom (F.obj j) c.pt => h.hom b) (c.w hjk)⟩
  let S : Subring (↑c.pt) := {
    carrier := {x | ∃ i y, (c.ι.app i).hom y = x}
    zero_mem' := by
      obtain ⟨i⟩ := IsFiltered.nonempty (C := J)
      exact ⟨i, 0, by simp⟩
    one_mem' := by
      obtain ⟨i⟩ := IsFiltered.nonempty (C := J)
      exact ⟨i, 1, by simp⟩
    add_mem' := by
      rintro x y hx hy
      obtain ⟨k, a, b, rfl, rfl⟩ := hcommon hx hy
      exact ⟨k, a + b, by simp⟩
    mul_mem' := by
      rintro x y hx hy
      obtain ⟨k, a, b, rfl, rfl⟩ := hcommon hx hy
      exact ⟨k, a * b, by simp⟩
    neg_mem' := by
      rintro x ⟨i, a, rfl⟩
      exact ⟨i, -a, by simp⟩ }
  let d : Cocone F := {
    pt := CommRingCat.of S
    ι := {
      app i := CommRingCat.ofHom (RingHom.codRestrict (c.ι.app i).hom S
        (fun x => ⟨i, x, rfl⟩))
      naturality i j f := by
        apply CommRingCat.hom_ext
        ext x
        apply Subtype.ext
        exact congrArg (fun h : CommRingCat.Hom (F.obj i) c.pt => h.hom x) (c.w f) }
  }
  let g := hc.desc d
  let inc : CommRingCat.of S ⟶ c.pt := CommRingCat.ofHom S.subtype
  have hg : g ≫ inc = 𝟙 c.pt := by
    apply hc.hom_ext
    intro i
    calc
      c.ι.app i ≫ g ≫ inc = (c.ι.app i ≫ g) ≫ inc := by simp [Category.assoc]
      _ = d.ι.app i ≫ inc := by rw [hc.fac]
      _ = c.ι.app i := by
        apply CommRingCat.hom_ext
        ext x
        rfl
  intro x
  have hx := congrArg (fun h : CommRingCat.Hom c.pt c.pt => h.hom x) hg
  change (g.hom x).val = x at hx
  obtain ⟨i, y, hy⟩ := (g.hom x).property
  exact ⟨i, y, by simpa [hx] using hy⟩

private noncomputable def gamma_mapCocone_isColimit
    {I : Type v} [Category.{v} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    (hD : ∀ i, IsAffine (D.obj i)) :
    IsColimit (Scheme.Γ.mapCocone c.op) := by
  letI : ∀ i, IsAffine (D.obj i) := hD
  letI : ∀ i, IsAffine ((D.op).obj i).unop := fun i => hD i.unop
  exact isColimitOfPreserves Scheme.Γ hc.op

private lemma exists_stage_section
    {I : Type v} [Category.{v} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    (hD : ∀ i, IsAffine (D.obj i)) (s : Γ(c.pt, ⊤)) :
    ∃ (i : I) (sᵢ : Γ(D.obj i, ⊤)), (c.π.app i).appTop sᵢ = s := by
  obtain ⟨i, sᵢ, hsᵢ⟩ := ring_colimit_surjective (D.op ⋙ Scheme.Γ)
    (Scheme.Γ.mapCocone c.op) (gamma_mapCocone_isColimit D c hc hD) s
  exact ⟨i.unop, sᵢ, hsᵢ⟩

private noncomputable def gamma_forget_mapCocone_isColimit
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] :
    IsColimit ((forget CommRingCat).mapCocone (Scheme.Γ.mapCocone c.op)) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨i, y, hy⟩ := exists_stage_section D c hc (fun _ => inferInstance) x
    exact ⟨Opposite.op i, y, hy.symm⟩
  · intro i x y h
    obtain ⟨j, g, hg⟩ := exists_equal_section_stage D c hc i.unop x y h
    exact ⟨Opposite.op j, g.op, hg⟩

private lemma exists_stage_ringHom
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)]
    (R : CommRingCat.{u}) (hR : Algebra.FinitePresentation ℤ R)
    (f : R ⟶ Γ(c.pt, ⊤)) :
    ∃ (i : I) (g : R ⟶ Γ(D.obj i, ⊤)), g ≫ (c.π.app i).appTop = f := by
  let F := D.op ⋙ Scheme.Γ
  let C := Scheme.Γ.mapCocone c.op
  let hC := gamma_mapCocone_isColimit D c hc (fun _ => inferInstance)
  let : PreservesColimit F (forget CommRingCat) :=
    preservesColimit_of_preserves_colimit_cocone hC
      (gamma_forget_mapCocone_isColimit D c hc)
  let Z := CommRingCat.of (ULift.{u} ℤ)
  let a : (Functor.const Iᵒᵖ).obj Z ⟶ F :=
    { app i := CommRingCat.isInitial.to (F.obj i)
      naturality _ _ _ := CommRingCat.isInitial.hom_ext _ _ }
  have hfp : (CommRingCat.isInitial.to R).hom.FinitePresentation := by
    rw [CommRingCat.isInitial.hom_ext (CommRingCat.isInitial.to R)
      (CommRingCat.ofHom ((algebraMap ℤ R).comp ULift.ringEquiv.toRingHom))]
    exact (RingHom.finitePresentation_algebraMap.mpr hR).comp
      (.of_bijective ULift.ringEquiv.bijective)
  obtain ⟨i, g, _, hg⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    Z F a (CommRingCat.isInitial.to R) C hC hfp f
    (fun _ => CommRingCat.isInitial.hom_ext _ _)
  exact ⟨i.unop, g, hg.symm⟩

private lemma appTop_transport
    {I : Type v} [Category.{v} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {i j : I} (f : i ⟶ j) (s : Γ(D.obj j, ⊤)) :
    (c.π.app i).appTop ((D.map f).appTop s) = (c.π.app j).appTop s := by
  have htransport := congrArg (fun g : CommRingCat.Hom _ _ => g.hom s)
    (congrArg Scheme.Hom.appTop (c.w f))
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    using htransport

private lemma exists_affine_model_of_isPushout
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [IsAffine c.pt] [∀ i, IsAffine (D.obj i)]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ c.pt)
    (P : MorphismProperty Scheme.{u})
    (hbase : ∀ {A B S : Scheme.{u}} [IsAffine A] [IsAffine B] [IsAffine S]
      (f : A ⟶ S) (g : B ⟶ S), P f → P (pullback.snd f g))
    {R B : CommRingCat.{u}} (r : R ⟶ Γ(c.pt, ⊤)) (g : R ⟶ B)
    (b : B ⟶ Γ(X, ⊤)) (hR : Algebra.FinitePresentation ℤ R)
    (hp : IsPushout r g f.appTop b) (hg : P (Spec.map g)) :
    ∃ (i : I) (Y : Over (D.obj i)), IsAffine Y.left ∧ P Y.hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj Y ≅ Over.mk f) := by
  obtain ⟨i, ri, hri⟩ := exists_stage_ringHom D c hc R hR r
  let q := (D.obj i).isoSpec.hom ≫ Spec.map ri
  have hq : c.π.app i ≫ q = c.pt.isoSpec.hom ≫ Spec.map r := by
    dsimp [q]
    rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality,
      Category.assoc, ← Spec.map_comp, hri]
  have hs : IsPullback (X.isoSpec.hom ≫ Spec.map b) f
      (Spec.map g) (c.pt.isoSpec.hom ≫ Spec.map r) := by
    apply (isPullback_SpecMap_of_isPushout r g f.appTop b hp).flip.of_iso
      X.isoSpec.symm (Iso.refl _) c.pt.isoSpec.symm (Iso.refl _)
    · simp
    · simpa using Scheme.isoSpec_inv_naturality f
    · simp
    · simp
  rw [← hq] at hs
  let Y : Over (D.obj i) := Over.mk (pullback.snd (Spec.map g) q)
  have h := hs.of_right' (IsPullback.of_hasPullback (Spec.map g) q)
  refine ⟨i, Y, ?_, hbase _ _ hg, ?_⟩
  · dsimp [Y]
    infer_instance
  exact ⟨(Over.isoMk h.isoPullback h.isoPullback_hom_snd).symm⟩

private lemma exists_affine_etale_model
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [IsAffine c.pt] [∀ i, IsAffine (D.obj i)]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ c.pt) [Etale f] :
    ∃ (i : I) (Y : Over (D.obj i)), IsAffine Y.left ∧ Etale Y.hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj Y ≅ Over.mk f) := by
  have hf : f.appTop.hom.Etale :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  let := f.appTop.hom.toAlgebra
  let : Algebra.Etale Γ(c.pt, ⊤) Γ(X, ⊤) := hf
  obtain ⟨R, B, _, _, hR, hB, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg ℤ Γ(c.pt, ⊤) Γ(X, ⊤)
  have hRfp : Algebra.FinitePresentation ℤ R :=
    Algebra.FinitePresentation.of_finiteType.mp ⟨R.fg_top.mpr hR⟩
  exact exists_affine_model_of_isPushout D c hc f (@Etale)
    (by intro A B S _ _ _ f g hf; let := hf; infer_instance)
    (CommRingCat.ofHom (algebraMap R Γ(c.pt, ⊤)))
    (CommRingCat.ofHom (algebraMap R B)) _ hRfp
    (isPushout_of_algEquiv_tensorProduct R Γ(c.pt, ⊤) B Γ(X, ⊤) e)
    (HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hB))

private lemma flat_finitePresentation_pullback_snd
    {A B S : Scheme.{u}} [IsAffine A] [IsAffine B] [IsAffine S]
    (f : A ⟶ S) (g : B ⟶ S) (hf : Flat f ∧ LocallyOfFinitePresentation f) :
    Flat (pullback.snd f g) ∧ LocallyOfFinitePresentation (pullback.snd f g) := by
  let := hf.1
  let := hf.2
  exact ⟨inferInstance, inferInstance⟩

open Algebra.FiniteTypeSystem in
private lemma exists_affine_flat_finitePresentation_model
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [IsAffine c.pt] [∀ i, IsAffine (D.obj i)]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ c.pt)
    [Flat f] [LocallyOfFinitePresentation f] :
    ∃ (i : I) (Y : Over (D.obj i)), IsAffine Y.left ∧
      (Flat Y.hom ∧ LocallyOfFinitePresentation Y.hom) ∧
      Nonempty ((Over.pullback (c.π.app i)).obj Y ≅ Over.mk f) := by
  let A := Γ(c.pt, ⊤)
  let B := Γ(X, ⊤)
  let := f.appTop.hom.toAlgebra
  let : Module.Flat A B := (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp inferInstance
  let : Algebra.FinitePresentation A B :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp inferInstance
  obtain ⟨R₀, S₀, _, _, _, _, _, _, _, _, _, _, hZ, hS₀, _, hpush, _⟩ :=
    Algebra.exists_subring_finiteType_int_isPushout_isBaseChange (R := A) (S := B) B
  let := hZ
  let := hS₀
  let := hpush
  obtain ⟨i, hi⟩ := exists_flat_stage_self R₀ S₀ (B := B)
  let R := Base R₀ i
  let S := Ring R₀ S₀ i
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have hR : Algebra.FinitePresentation ℤ R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hS : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hp : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R S)) f.appTop
      (CommRingCat.ofHom (algebraMap S B)) :=
    CommRingCat.isPushout_iff_isPushout.mpr (ringToRing_isPushout R₀ S₀ (S := B) i)
  exact exists_affine_model_of_isPushout D c hc f
    (fun _ _ f => Flat f ∧ LocallyOfFinitePresentation f) flat_finitePresentation_pullback_snd
    _ _ _ hR hp ⟨HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr hi),
      HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr hS)⟩

private lemma exists_stage_sections
    {I : Type v} [Category.{v} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    (hD : ∀ i, IsAffine (D.obj i)) {J : Type w} [Finite J]
    (s : J → Γ(c.pt, ⊤)) :
    ∃ (i : I) (t : J → Γ(D.obj i, ⊤)),
      ∀ j, (c.π.app i).appTop (t j) = s j := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  choose i₀ t₀ ht₀ using fun j : J => exists_stage_section D c hc hD (s j)
  obtain ⟨i, ⟨e⟩⟩ := exists_common_predecessor_of_finite i₀
  refine ⟨i, fun j => (D.map (e j)).appTop (t₀ j), fun j => ?_⟩
  exact (appTop_transport D c (e j) (t₀ j)).trans (ht₀ j)

private lemma exists_stage_span_eq_top
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] (i : I)
    {J : Type w} [Finite J] (t : J → Γ(D.obj i, ⊤))
    (ht : Ideal.span (Set.range (fun j => (c.π.app i).appTop (t j))) = ⊤) :
    ∃ (k : I) (g : k ⟶ i),
      Ideal.span (Set.range (fun j => (D.map g).appTop (t j))) = ⊤ := by
  classical
  let := Fintype.ofFinite J
  have h1 : (1 : Γ(c.pt, ⊤)) ∈
      Ideal.span (Set.range (fun j => (c.π.app i).appTop (t j))) :=
    (Ideal.eq_top_iff_one _).mp ht
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  obtain ⟨l, b, hb⟩ := exists_stage_sections D c hc (fun _ => inferInstance) a
  obtain ⟨k, g, h, _⟩ := IsCofilteredOrEmpty.cone_objs i l
  let t' j := (D.map g).appTop (t j)
  let b' j := (D.map h).appTop (b j)
  have he : (c.π.app k).appTop (∑ j, b' j * t' j) = (c.π.app k).appTop 1 := by
    simpa only [map_sum, map_mul, map_one, t', b', appTop_transport, hb] using ha
  obtain ⟨k', e, he'⟩ := exists_equal_section_stage D c hc k _ _ he
  refine ⟨k', e ≫ g, (Ideal.eq_top_iff_one _).mpr ?_⟩
  have hs : ∑ j, (D.map e).appTop (b' j) * (D.map (e ≫ g)).appTop (t j) = 1 := by
    simpa only [map_sum, map_mul, map_one, t', D.map_comp, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply] using he'
  rw [← hs]
  exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

private lemma iSup_basicOpen_eq_top_iff_span
    {X : Scheme.{u}} [IsAffine X] {J : Type w} (t : J → Γ(X, ⊤)) :
    (⨆ j, X.basicOpen (t j)) = ⊤ ↔ Ideal.span (Set.range t) = ⊤ := by
  have heq : (⨆ j, X.basicOpen (t j)) =
      ⨆ j : Set.range t, X.basicOpen j.1 := by
    apply le_antisymm
    · apply iSup_le
      intro j
      exact le_iSup_of_le ⟨t j, ⟨j, rfl⟩⟩ le_rfl
    · apply iSup_le
      rintro ⟨x, ⟨j, rfl⟩⟩
      exact le_iSup_of_le j le_rfl
  rw [heq]
  exact (isAffineOpen_top X).iSup_basicOpen_eq_self_iff

private lemma exists_stage_preimage_eq_top
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [IsAffine c.pt] [∀ i, IsAffine (D.obj i)]
    (i : I) (W : (D.obj i).Opens) (hW : IsCompact (W : Set (D.obj i)))
    (h : (c.π.app i) ⁻¹ᵁ W = ⊤) :
    ∃ (k : I) (g : k ⟶ i), (D.map g) ⁻¹ᵁ W = ⊤ := by
  classical
  obtain ⟨s, hs, hsW⟩ :=
    isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen.mp ⟨hW, W.isOpen⟩
  let : Finite s := hs
  have heq : W = ⨆ j : s, (D.obj i).basicOpen j.1 := by
    apply TopologicalSpace.Opens.ext
    simpa only [TopologicalSpace.Opens.coe_iSup, Set.iUnion_subtype] using hsW
  have key {Y : Scheme.{u}} [IsAffine Y] (p : Y ⟶ D.obj i) :
      p ⁻¹ᵁ W = ⊤ ↔ Ideal.span (Set.range fun j : s => p.appTop j.1) = ⊤ := by
    rw [heq, Scheme.Hom.preimage_iSup]
    simp only [Scheme.preimage_basicOpen_top]
    exact iSup_basicOpen_eq_top_iff_span _
  obtain ⟨k, g, hg⟩ := exists_stage_span_eq_top D c hc i (fun j : s => j.1)
    ((key (Y := c.pt) (c.π.app i)).mp h)
  exact ⟨k, g, (key (D.map g)).mpr hg⟩

private lemma range_eq_of_over_iso {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) :
    Set.range X.hom = Set.range Y.hom := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e.hom.left y, congrArg (fun f : X.left ⟶ S => f y) e.hom.w⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.inv.left y, congrArg (fun f : Y.left ⟶ S => f y) e.inv.w⟩

/-- Pulling back along `p` then `q` is pulling back along `p ≫ q`, up to iso. -/
private lemma nonempty_pullback_comp_iso {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    {r : A ⟶ C} (h : p ≫ q = r) (Y : Over C) {Z : Over A}
    (e : (Over.pullback r).obj Y ≅ Z) :
    Nonempty ((Over.pullback p).obj ((Over.pullback q).obj Y) ≅ Z) := by
  subst h
  exact ⟨((Over.pullbackComp p q).app Y).symm ≪≫ e⟩

private lemma exists_covering_of_models
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [IsAffine c.pt] [∀ i, IsAffine (D.obj i)]
    {J : Type w} [Finite J] (X : J → Over c.pt)
    (P : MorphismProperty Scheme.{u})
    (hbase : ∀ {A B S : Scheme.{u}} [IsAffine A] [IsAffine B] [IsAffine S]
      (f : A ⟶ S) (g : B ⟶ S), P f → P (pullback.snd f g))
    (hmodels : ∀ j, ∃ (i : I) (Y : Over (D.obj i)),
      IsAffine Y.left ∧ P Y.hom ∧ UniversallyOpen Y.hom ∧
        Nonempty ((Over.pullback (c.π.app i)).obj Y ≅ X j))
    (hcover : (⋃ j, Set.range (X j).hom) = Set.univ) :
    ∃ (i : I) (Y : J → Over (D.obj i)),
      (∀ j, IsAffine (Y j).left) ∧ (∀ j, P (Y j).hom) ∧
      (⋃ j, Set.range (Y j).hom) = Set.univ ∧
      ∀ j, Nonempty ((Over.pullback (c.π.app i)).obj (Y j) ≅ X j) := by
  classical
  choose i Y hY hP hO e using hmodels
  obtain ⟨k, ⟨g⟩⟩ := exists_common_predecessor_of_finite i
  let Z j := (Over.pullback (D.map (g j))).obj (Y j)
  have hZ j : IsAffine (Z j).left := by
    let := hY j
    dsimp [Z]
    infer_instance
  have hZP j : P (Z j).hom := by
    let := hY j
    exact hbase _ _ (hP j)
  have hZO j : UniversallyOpen (Z j).hom := by
    let := hO j
    dsimp [Z]
    infer_instance
  have eZ j : Nonempty ((Over.pullback (c.π.app k)).obj (Z j) ≅ X j) := by
    exact nonempty_pullback_comp_iso _ _ (c.w (g j)) (Y j) (e j).some
  let W : (D.obj k).Opens :=
    ⟨⋃ j, Set.range (Z j).hom, isOpen_iUnion (fun j => by
      let := hZO j
      simpa only [Set.image_univ] using (Z j).hom.isOpenMap _ isOpen_univ)⟩
  have hW : IsCompact (W : Set (D.obj k)) := by
    apply isCompact_iUnion
    intro j
    let := hZ j
    exact isCompact_range (Z j).hom.continuous
  have hWlim : (c.π.app k) ⁻¹ᵁ W = ⊤ := by
    apply TopologicalSpace.Opens.ext
    change (c.π.app k) ⁻¹' (⋃ j, Set.range (Z j).hom) = Set.univ
    rw [Set.preimage_iUnion]
    simp_rw [← Scheme.Pullback.range_snd]
    rw [← hcover]
    exact Set.iUnion_congr fun j => range_eq_of_over_iso (eZ j).some
  obtain ⟨l, h, hh⟩ := exists_stage_preimage_eq_top D c hc k W hW hWlim
  let Z' j := (Over.pullback (D.map h)).obj (Z j)
  refine ⟨l, Z', ?_, ?_, ?_, ?_⟩
  · intro j
    let := hZ j
    dsimp [Z']
    infer_instance
  · intro j
    let := hZ j
    exact hbase _ _ (hZP j)
  · change (⋃ j, Set.range (pullback.snd (Z j).hom (D.map h))) = Set.univ
    simp_rw [Scheme.Pullback.range_snd]
    rw [← Set.preimage_iUnion]
    exact congrArg (fun U : (D.obj l).Opens => (U : Set (D.obj l))) hh
  · intro j
    exact nonempty_pullback_comp_iso _ _ (c.w h) (Z j) (eZ j).some

/-- A finite standard étale covering of an affine inverse limit descends to a
standard étale covering at some stage. -/
@[stacks 049N "covering_existence"]
theorem exists_standardEtaleCovering_of_isLimit
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [IsAffine c.pt] [∀ i, IsAffine (D.obj i)]
    (𝒰 : c.pt.AffineCover.{w} @Etale) [Finite 𝒰.I₀] :
    ∃ (i : I) (𝒰ᵢ : (D.obj i).AffineCover.{w} @Etale)
      (_ : Finite 𝒰ᵢ.I₀) (e : 𝒰.I₀ ≃ 𝒰ᵢ.I₀),
      ∀ j : 𝒰.I₀,
        Nonempty ((Over.pullback (c.π.app i)).obj (Over.mk (𝒰ᵢ.f (e j))) ≅
          Over.mk (𝒰.f j)) := by
  classical
  have hm (j : 𝒰.I₀) : ∃ (i : I) (Y : Over (D.obj i)),
      IsAffine Y.left ∧ Etale Y.hom ∧ UniversallyOpen Y.hom ∧
        Nonempty ((Over.pullback (c.π.app i)).obj Y ≅ Over.mk (𝒰.f j)) := by
    let := 𝒰.map_prop j
    obtain ⟨i, Y, hY, hE, he⟩ := exists_affine_etale_model D c hc (𝒰.f j)
    let := hE
    exact ⟨i, Y, hY, hE, inferInstance, he⟩
  obtain ⟨i, Y, hY, hE, hsurj, he⟩ := exists_covering_of_models D c hc
    (fun j => Over.mk (𝒰.f j)) (@Etale)
    (by intro A B S _ _ _ f g hf; let := hf; infer_instance) hm
    (Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr ⟨𝒰.idx x, 𝒰.covers x⟩)
  let : ∀ j, IsAffine (Y j).left := hY
  let fi j := (Y j).left.isoSpec.inv ≫ (Y j).hom
  have hfi (x : D.obj i) : ∃ j y, fi j y = x := by
    obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp (hsurj.ge (Set.mem_univ x))
    exact ⟨j, (Y j).left.isoSpec.hom y, by simp [fi, ← Scheme.Hom.comp_apply]⟩
  let V : (D.obj i).AffineCover.{w} (@Etale) :=
    { I₀ := 𝒰.I₀
      X j := Γ((Y j).left, ⊤)
      f := fi
      idx x := (hfi x).choose
      covers x := (hfi x).choose_spec
      map_prop j := by let := hE j; dsimp [fi]; infer_instance }
  refine ⟨i, V, inferInstanceAs (Finite 𝒰.I₀), Equiv.refl _, fun j => ?_⟩
  let ej : Over.mk (fi j) ≅ Y j := Over.isoMk (Y j).left.isoSpec.symm rfl
  exact ⟨(Over.pullback (c.π.app i)).mapIso ej ≪≫ (he j).some⟩

/-- A finite standard fppf covering of an affine inverse limit descends to a
standard fppf covering at some stage. -/
@[stacks 049N "covering_existence"]
theorem exists_standardFppfCovering_of_isLimit
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)]
    {J : Type w} (U : J → Scheme.{u}) (f : ∀ j, U j ⟶ c.pt)
    (hf : IsStandardFppfCovering U f) :
    ∃ (i : I) (Uᵢ : J → Scheme.{u}) (fᵢ : ∀ j, Uᵢ j ⟶ D.obj i),
      IsStandardFppfCovering Uᵢ fᵢ ∧
        ∀ j : J,
          Nonempty ((Over.pullback (c.π.app i)).obj (Over.mk (fᵢ j)) ≅
            Over.mk (f j)) := by
  let := hf.affine_target
  let := hf.finite_index
  let := hf.affine_source
  have hm (j : J) : ∃ (i : I) (Y : Over (D.obj i)),
      IsAffine Y.left ∧ (Flat Y.hom ∧ LocallyOfFinitePresentation Y.hom) ∧
        UniversallyOpen Y.hom ∧
        Nonempty ((Over.pullback (c.π.app i)).obj Y ≅ Over.mk (f j)) := by
    let := hf.flat j
    let := (hf.finite_presentation j).1
    obtain ⟨i, Y, hY, hP, he⟩ := exists_affine_flat_finitePresentation_model D c hc (f j)
    let := hP.1
    let := hP.2
    exact ⟨i, Y, hY, hP, inferInstance, he⟩
  obtain ⟨i, Y, hY, hP, hsurj, he⟩ := exists_covering_of_models D c hc
    (fun j => Over.mk (f j)) (fun _ _ f => Flat f ∧ LocallyOfFinitePresentation f)
    flat_finitePresentation_pullback_snd hm hf.jointly_surjective
  let := hY
  refine ⟨i, fun j => (Y j).left, fun j => (Y j).hom, ?_, he⟩
  exact ⟨inferInstance, inferInstance, hY, fun j => (hP j).1,
    fun j => ⟨(hP j).2, inferInstance, inferInstance⟩, hsurj⟩

end AlgebraicGeometry
