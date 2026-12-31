/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Vtopology/CoveringExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
import Mathlib.AlgebraicGeometry.QuasiAffine
import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.FaithfullyFlatModel

/-!
# Coverings of a limit of affine schemes

Let `T` be the limit of a cofiltered diagram of affine schemes `D i`. A finite standard étale or
fppf covering of `T` is the inverse image of such a covering of some `D i`: its morphisms are base
changes of étale or flat morphisms over schemes of finite presentation over `ℤ`, to which `T ⟶ D i`
maps for some `i`.

## Main results

* `AlgebraicGeometry.exists_standardEtaleCovering_of_isLimit`: étale coverings.
* `AlgebraicGeometry.exists_standardFppfCovering_of_isLimit`: fppf coverings.

## References

* [Stacks Project, Tag 049N](https://stacks.math.columbia.edu/tag/049N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry

/-- The morphism `f` is the base change of a morphism `g : A ⟶ S` with `P`, where `A` and `S` are
affine and `S` is of finite presentation over `ℤ`. -/
private def HasFinitePresentationModel (P : MorphismProperty Scheme.{u}) {X T : Scheme.{u}}
    (f : X ⟶ T) : Prop :=
  ∃ (A S : Scheme.{u}) (g : A ⟶ S) (a : X ⟶ A) (s : T ⟶ S), IsAffine A ∧ IsAffine S ∧
    LocallyOfFinitePresentation (specULiftZIsTerminal.from S) ∧ P g ∧ IsPullback a f g s

/-- If the ring homomorphism of `f` is the base change of `g : R ⟶ B` with `P`, where `R` is of
finite presentation over `ℤ`, then `f` has a model of finite presentation. -/
private lemma HasFinitePresentationModel.of_isPushout {P : MorphismProperty Scheme.{u}}
    {X T : Scheme.{u}} [IsAffine X] [IsAffine T] (f : X ⟶ T) {R B : CommRingCat.{u}}
    {r : R ⟶ Γ(T, ⊤)} {g : R ⟶ B} {b : B ⟶ Γ(X, ⊤)} (hR : Algebra.FinitePresentation ℤ R)
    (h : IsPushout r g f.appTop b) (hg : P (Spec.map g)) : HasFinitePresentationModel P f := by
  refine ⟨_, _, Spec.map g, X.isoSpec.hom ≫ Spec.map b, T.isoSpec.hom ≫ Spec.map r, inferInstance,
    inferInstance, ?_, hg, ?_⟩
  · let φ : CommRingCat.of (ULift.{u} ℤ) ⟶ R :=
      CommRingCat.ofHom ((algebraMap ℤ R).comp ULift.ringEquiv.toRingHom)
    rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from (Spec R)) (Spec.map φ)]
    exact HasRingHomProperty.Spec_iff.mpr ((RingHom.finitePresentation_algebraMap.mpr hR).comp
      (.of_bijective ULift.ringEquiv.bijective))
  · refine (isPullback_SpecMap_of_isPushout r g f.appTop b h).flip.of_iso
      X.isoSpec.symm (Iso.refl _) T.isoSpec.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simpa using Scheme.isoSpec_inv_naturality f
    · simp
    · simp

/-- An étale morphism of affine schemes has an étale model of finite presentation. -/
private lemma hasFinitePresentationModel_of_etale {X T : Scheme.{u}} [IsAffine X] [IsAffine T]
    (f : X ⟶ T) [Etale f] : HasFinitePresentationModel @Etale f := by
  let := f.appTop.hom.toAlgebra
  have : Algebra.Etale Γ(T, ⊤) Γ(X, ⊤) :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp ‹Etale f›
  obtain ⟨R, B, _, _, hR, hB, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg ℤ Γ(T, ⊤) Γ(X, ⊤)
  exact .of_isPushout f (r := CommRingCat.ofHom (algebraMap R Γ(T, ⊤)))
    (g := CommRingCat.ofHom (algebraMap R B))
    (Algebra.FinitePresentation.of_finiteType.mp ⟨R.fg_top.mpr hR⟩)
    (isPushout_of_algEquiv_tensorProduct R Γ(T, ⊤) B Γ(X, ⊤) e)
    (HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hB))


open Algebra.FiniteTypeSystem in
/-- A flat morphism of finite presentation of affine schemes has a flat model of finite
presentation. -/
private lemma hasFinitePresentationModel_of_flat {X T : Scheme.{u}} [IsAffine X] [IsAffine T]
    (f : X ⟶ T) [Flat f] [LocallyOfFinitePresentation f] :
    HasFinitePresentationModel (@Flat ⊓ @LocallyOfFinitePresentation) f := by
  let A := Γ(T, ⊤)
  let B := Γ(X, ⊤)
  let := f.appTop.hom.toAlgebra
  have : Module.Flat A B := (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp ‹_›
  have : Algebra.FinitePresentation A B :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp ‹_›
  obtain ⟨R₀, S₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    Algebra.exists_subring_finiteType_int_isPushout_isBaseChange (R := A) (S := B) B
  obtain ⟨i, hi⟩ := exists_flat_stage_self R₀ S₀ (B := B)
  let R := Base R₀ i
  let S := Ring R₀ S₀ i
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have hS : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact .of_isPushout f (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
    (CommRingCat.isPushout_iff_isPushout.mpr (ringToRing_isPushout R₀ S₀ (S := B) i))
    ⟨HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr hi),
      HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr hS)⟩

/-- Descent of finite coverings along a small affine inverse limit. -/
private lemma exists_covering_of_isLimit_of_small {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hP : ∀ ⦃X Y : Scheme.{u}⦄ (p : X ⟶ Y), P p → UniversallyOpen p)
    {J : Type w} [Finite J] {X : J → Scheme.{u}} (f : ∀ j, X j ⟶ c.pt)
    (hf : ∀ j, HasFinitePresentationModel P (f j)) (hcov : ∀ x, ∃ j, x ∈ Set.range (f j)) :
    ∃ (i : I) (Y : J → Scheme.{u}) (p : ∀ j, Y j ⟶ D.obj i),
      (∀ j, IsAffine (Y j)) ∧ (∀ j, P (p j)) ∧ (∀ x, ∃ j, x ∈ Set.range (p j)) ∧
        ∀ j, ∃ b, IsPullback b (f j) (p j) (c.π.app i) := by
  classical
  choose A S g a s hA hS hSfp hg h using hf
  let t : D ⟶ (Functor.const I).obj (Spec (.of (ULift.{u} ℤ))) :=
    { app _ := specULiftZIsTerminal.from _
      naturality _ _ _ := specULiftZIsTerminal.hom_ext _ _ }
  choose i q hq _ using fun j ↦ Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t
    (specULiftZIsTerminal.from (S j)) c hc (s j)
    (NatTrans.ext (funext fun _ ↦ specULiftZIsTerminal.hom_ext _ _))
  have := Fintype.ofFinite J
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let e (j) : k ⟶ i j := (hk (Finset.mem_image_of_mem i (Finset.mem_univ j))).some
  let W : (D.obj k).Opens := ⨆ j, (D.map (e j) ≫ q j) ⁻¹ᵁ
    ⟨Set.range (g j), have := hP _ (hg j); (g j).isOpenMap.isOpen_range⟩
  have hW : c.π.app k ⁻¹ᵁ W = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨j, y, rfl⟩ := hcov x
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨j, a j y, ?_⟩
    simp only [← Scheme.Hom.comp_apply, (h j).w, ← hq, ← c.w (e j), Category.assoc]
  obtain ⟨l, d, hd⟩ := exists_map_eq_top D c hc W hW
  let r (j) : D.obj l ⟶ S j := D.map d ≫ D.map (e j) ≫ q j
  have hr (j) : c.π.app l ≫ r j = s j := by simp [r, hq]
  refine ⟨l, fun j ↦ pullback (g j) (r j), fun j ↦ pullback.snd (g j) (r j), fun j ↦ ?_,
    fun j ↦ P.pullback_snd _ _ (hg j), fun x ↦ ?_, fun j ↦ ⟨_, .of_right' ((hr j).symm ▸ h j)
      (.of_hasPullback (g j) (r j))⟩⟩
  · have := hA j
    have := hS j
    infer_instance
  · obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hd.ge (Set.mem_univ x) : D.map d x ∈ W)
    exact ⟨j, by rw [Scheme.Pullback.range_snd]; exact hj⟩

/-- Let `D` be a cofiltered diagram of affine schemes with limit `T`. A finite covering of `T` whose
morphisms have models with `P` is the inverse image of such a covering of some `D i`. -/
private lemma exists_covering_of_isLimit {I : Type v} [Category.{v} I] [IsCofiltered I]
    [EssentiallySmall.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hP : ∀ ⦃X Y : Scheme.{u}⦄ (p : X ⟶ Y), P p → UniversallyOpen p)
    {J : Type w} [Finite J] {X : J → Scheme.{u}} (f : ∀ j, X j ⟶ c.pt)
    (hf : ∀ j, HasFinitePresentationModel P (f j)) (hcov : ∀ x, ∃ j, x ∈ Set.range (f j)) :
    ∃ (i : I) (Y : J → Scheme.{u}) (p : ∀ j, Y j ⟶ D.obj i),
      (∀ j, IsAffine (Y j)) ∧ (∀ j, P (p j)) ∧ (∀ x, ∃ j, x ∈ Set.range (p j)) ∧
        ∀ j, ∃ b, IsPullback b (f j) (p j) (c.π.app i) :=
  let F := (equivSmallModel.{u} I).inverse
  have : IsCofiltered (SmallModel.{u} I) := .of_equivalence (equivSmallModel.{u} I)
  have : ∀ i, IsAffine ((F ⋙ D).obj i) := fun i ↦ inferInstanceAs (IsAffine (D.obj (F.obj i)))
  have ⟨i, h⟩ := exists_covering_of_isLimit_of_small (F ⋙ D) (c.whisker F)
    ((Functor.Initial.isLimitWhiskerEquiv F c).symm hc) P hP f hf hcov
  ⟨F.obj i, h⟩

/-- A cartesian square identifies `f` with the base change of `p`. -/
private lemma nonempty_pullback_iso {X Y S T : Scheme.{u}} {b : X ⟶ Y} {f : X ⟶ T} {p : Y ⟶ S}
    {π : T ⟶ S} (h : IsPullback b f p π) :
    Nonempty ((Over.pullback π).obj (Over.mk p) ≅ Over.mk f) :=
  ⟨(Over.isoMk h.isoPullback h.isoPullback_hom_snd :
    Over.mk f ≅ Over.mk (pullback.snd p π)).symm⟩

/-- A finite standard étale covering of an affine inverse limit is the inverse image of a finite
standard étale covering of a scheme of the inverse system. -/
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
  have hE (j) : Etale (𝒰.f j) := 𝒰.map_prop j
  obtain ⟨i, Y, p, _, hp, hcov, h⟩ := exists_covering_of_isLimit D c hc @Etale
    (fun _ _ _ _ ↦ inferInstance) 𝒰.f (fun j ↦ hasFinitePresentationModel_of_etale (𝒰.f j))
    fun x ↦ ⟨𝒰.idx x, 𝒰.covers x⟩
  have hcov' (x) : ∃ j y, ((Y j).isoSpec.inv ≫ p j) y = x := by
    obtain ⟨j, y, rfl⟩ := hcov x
    exact ⟨j, (Y j).isoSpec.hom y, by simp [← Scheme.Hom.comp_apply]⟩
  choose idx hidx using hcov'
  refine ⟨i, ⟨𝒰.I₀, fun j ↦ Γ(Y j, ⊤), fun j ↦ (Y j).isoSpec.inv ≫ p j, idx, hidx,
    fun j ↦ have := hp j; inferInstance⟩, ‹_›, .refl _, fun j ↦ ?_⟩
  obtain ⟨b, hb⟩ := h j
  let e : Over.mk ((Y j).isoSpec.inv ≫ p j) ≅ Over.mk (p j) := Over.isoMk (Y j).isoSpec.symm rfl
  exact ⟨(Over.pullback (c.π.app i)).mapIso e ≪≫ (nonempty_pullback_iso hb).some⟩

/-- A standard fppf covering of an affine inverse limit is the inverse image of a standard fppf
covering of a scheme of the inverse system. -/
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
  have := hf.affine_target
  have := hf.finite_index
  have := hf.affine_source
  have := hf.flat
  have hfp (j) := (hf.finite_presentation j).1
  have : (@Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    .inf (P := @Flat) (Q := @LocallyOfFinitePresentation)
  obtain ⟨i, Y, p, hY, hp, hcov, h⟩ := exists_covering_of_isLimit D c hc
    (@Flat ⊓ @LocallyOfFinitePresentation) (fun _ _ _ h ↦ have := h.1; have := h.2; inferInstance)
    f (fun j ↦ hasFinitePresentationModel_of_flat (f j))
    fun x ↦ Set.mem_iUnion.mp (hf.jointly_surjective.ge (Set.mem_univ x))
  exact ⟨i, Y, p, ⟨inferInstance, inferInstance, hY, fun j ↦ (hp j).1,
    fun j ↦ ⟨(hp j).2, inferInstance, inferInstance⟩,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hcov x)⟩,
    fun j ↦ (h j).elim fun _ hb ↦ nonempty_pullback_iso hb⟩

end AlgebraicGeometry
