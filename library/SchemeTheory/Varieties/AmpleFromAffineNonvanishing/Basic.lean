/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleFromAffineNonvanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.SheavesOfModules.Generators.TensorGloballyGenerated
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.Tags.StacksAttribute

/-!
# Ample invertible modules from affine nonvanishing loci

The nonvanishing locus of a tensor product of global sections is the intersection of the
nonvanishing loci of the factors. So a quasi-compact scheme that is covered by affine nonvanishing
loci of sections of globally generated invertible modules has an ample invertible module. This
applies to Noetherian integral separated schemes of dimension one.

## Main definitions

* `DCAG.SheafOfModules.tensorSections`: the tensor product of two global sections.

## Main results

* `DCAG.SheafOfModules.nonvanishingLocus_tensorSections`: the nonvanishing locus of a tensor
  product.
* `DCAG.SheafOfModules.exists_generatingSection_nonvanishing`: some member of a generating family of
  sections of an invertible module does not vanish at a given point.
* `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_globallyGenerated_affine_nonvanishing`: the
  existence of an ample invertible module.
* `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one`: schemes of dimension
  one.

## References

* [Stacks Project, Tag 09NC](https://stacks.math.columbia.edu/tag/09NC)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpStalk grpGerm)
open scoped TensorProduct

universe u

namespace DCAG.SheafOfModules

section TensorSections

variable {X : RingedSpace.{u, u}}

/-- The tensor product `s ⊗ t` of global sections of `F` and `G`: over an open `U` it is the image
of `s|_U ⊗ t|_U` in the sheaf tensor product. -/
noncomputable def tensorSections (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : F.sections) (t : G.sections) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦ DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G U
      (s.eval U ⊗ₜ[X.presheaf.obj U] t.eval U))
    (fun U V f ↦
      (PresheafOfModules.naturality_apply
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨X.presheaf, X.IsSheaf⟩).unit.app
          (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)) f
        (s.eval U ⊗ₜ[X.presheaf.obj U] t.eval U)).symm.trans
        (congrArg (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G V)
          ((ModuleCat.tensorRestrictMap_tmul (X.presheaf.map f).hom (F.val.restrictₛₗ f)
            (G.val.restrictₛₗ f) _ _).trans
            (congrArg₂ (· ⊗ₜ[X.presheaf.obj V] ·) (PresheafOfModules.sections_property s f)
              (PresheafOfModules.sections_property t f)))))

/-- The value of `tensorSections F G s t` over `U` is the image of `s|_U ⊗ t|_U`. -/
@[simp]
theorem tensorSections_eval (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : F.sections) (t : G.sections) (U : (Opens X.carrier)ᵒᵖ) :
    (tensorSections F G s t).eval U =
      DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G U
        (s.eval U ⊗ₜ[X.presheaf.obj U] t.eval U) := rfl

end TensorSections

section Algebra

/-- Over a field the tensor product of two nonzero vectors is nonzero. -/
theorem tmul_ne_zero_of_ne_zero {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[K] w ≠ (0 : V ⊗[K] W) := by
  obtain ⟨f, hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff K v).mp hv)
  obtain ⟨g, hg⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff K w).mp hw)
  refine fun h ↦ mul_ne_zero hf hg ?_
  simpa using congrArg (TensorProduct.lid K K ∘ TensorProduct.map f g) h

/-- The class of `m` in `(R ⧸ 𝔪) ⊗ M` is nonzero if and only if `m ∉ 𝔪 M`. -/
private theorem one_tmul_ne_zero_iff_notMem_maximalIdeal_smul_top {R M : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] (m : M) :
    ((1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] m ≠ 0) ↔
      m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  rw [ne_eq, ← LinearEquiv.map_eq_zero_iff
      (TensorProduct.quotTensorEquivQuotSMul M (IsLocalRing.maximalIdeal R)),
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]

/-- Over a local ring `m ⊗ n` is not in `𝔪 (M ⊗ N)` if and only if `m ∉ 𝔪 M` and `n ∉ 𝔪 N`. -/
theorem tmul_notMem_maximalIdeal_smul_top_iff {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsLocalRing R] (m : M) (n : N) :
    m ⊗ₜ[R] n ∉ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (M ⊗[R] N))) ↔
      m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ∧
      n ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
  let K : Type _ := R ⧸ IsLocalRing.maximalIdeal R
  let _ : Field K := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  let e := TensorProduct.AlgebraTensorModule.distribBaseChange R K M N
  have he : e ((1 : K) ⊗ₜ[R] (m ⊗ₜ[R] n)) = ((1 : K) ⊗ₜ[R] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] n) :=
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul ..
  rw [← one_tmul_ne_zero_iff_notMem_maximalIdeal_smul_top,
    ← one_tmul_ne_zero_iff_notMem_maximalIdeal_smul_top,
    ← one_tmul_ne_zero_iff_notMem_maximalIdeal_smul_top]
  refine (e.map_ne_zero_iff.symm.trans (iff_of_eq (congrArg (· ≠ 0) he))).trans
    ⟨fun h ↦ ⟨fun hm ↦ h ?_, fun hn ↦ h ?_⟩, fun h ↦ tmul_ne_zero_of_ne_zero h.1 h.2⟩
  · exact (congrArg (· ⊗ₜ[K] _) hm).trans (TensorProduct.zero_tmul _ _)
  · exact (congrArg (_ ⊗ₜ[K] ·) hn).trans (TensorProduct.tmul_zero _ _)

/-- If a family spans a module `M` over a local ring and `𝔪 M ≠ M`, then some member is not in
`𝔪 M`. -/
theorem exists_notMem_maximalIdeal_smul_top_of_span_eq_top
    {R M I : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] (f : I → M)
    (hspan : Submodule.span R (Set.range f) = ⊤)
    (hproper : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤) :
    ∃ i, f i ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  by_contra h
  push Not at h
  refine hproper (le_antisymm le_top ?_)
  simpa [hspan] using
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i :
      Set.range f ⊆ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) : Submodule R M))

end Algebra

section Nonvanishing

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- The nonvanishing locus of `s ⊗ t` is the intersection of those of `s` and `t`. -/
@[ega "0 5.5.3" "more general", ega "II 4.6.13.1" "(ii), for two factors"]
theorem nonvanishingLocus_tensorSections
    (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : F.sections) (t : G.sections) :
    nonvanishingLocus (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G)
      (tensorSections F G s t) =
      nonvanishingLocus F s ∩ nonvanishingLocus G t := by
  ext x
  -- The module structure of the stalk, which instance search does not find for the tensor sheaf.
  let := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G).val x
  have hs : DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X x F G
      (grpGerm X (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj
          G).val x ⊤ (Opens.mem_top x)
        ((tensorSections F G s t).eval (op ⊤))) =
      grpGerm X F.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) ⊗ₜ[ringStalk X x]
        grpGerm X G.val x ⊤ (Opens.mem_top x) (t.eval (op ⊤)) := by
    rw [tensorSections_eval]
    exact DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_germ X x F G ⊤
      (Opens.mem_top x) (s.eval (op ⊤)) (t.eval (op ⊤))
  simp only [Set.mem_inter_iff, nonvanishingLocus, Set.mem_ofPred_eq]
  rw [← mem_smul_top_iff_of_linearEquiv (IsLocalRing.maximalIdeal (ringStalk X x))
    (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X x F G), hs]
  exact tmul_notMem_maximalIdeal_smul_top_iff _ _

/-- For an invertible module `L` and a point `x` one has `𝔪_x L_x ≠ L_x`. -/
theorem maximalIdeal_smul_top_ne_top_of_isInvertible
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] (x : X.carrier) :
    IsLocalRing.maximalIdeal (ringStalk X x) •
      (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) ≠ ⊤ := by
  obtain ⟨W, hxW, a, ha⟩ := exists_notMem_maximalIdeal_smul_top_of_isInvertible L x
  exact fun h ↦ ha (by simp [h])

end Nonvanishing

/-- For every point `x`, some member of a generating family of global sections of an invertible
module does not vanish at `x`. -/
theorem exists_generatingSection_nonvanishing {X : Scheme.{u}} (L : X.Modules)
    [IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L]
    (g : L.GeneratingSections) (x : X) :
    ∃ i : g.I, x ∈ nonvanishingOpen (X := X.toRingedSpace) L (g.s i) := by
  have hproper := maximalIdeal_smul_top_ne_top_of_isInvertible (X := X.toRingedSpace) L x
  let _ := TensorStalkRingedSpace.stalkModule X.toRingedSpace L.val x
  have hspan : Submodule.span (ringStalk X.toRingedSpace x)
      (Set.range fun i : g.I ↦ grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x)
        ((g.s i).eval (op ⊤))) = ⊤ :=
    span_eq_top_of_ringEquiv _ _
      (SemilinearStalk.commStalkRingEquiv X.toRingedSpace.presheaf x)
      (SemilinearStalk.comm_smul_eq X.toRingedSpace.presheaf x L.val) _
      ((AlgebraicGeometry.generates_iff_stalkwise_generates
        (structureSheafRing X.toRingedSpace) L g.s).mp g.epi x)
  exact exists_notMem_maximalIdeal_smul_top_of_span_eq_top _ hspan hproper

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules DCAG.AlgebraicGeometry.AmpleDimensionOne

/-- The nonvanishing locus of `s ⊗ t` is the intersection of those of `s` and `t`, as an open. -/
private theorem nonvanishingOpen_tensorSections {Y : Scheme.{u}} (L M : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L]
    [DCAG.SheafOfModules.IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property M]
    (s : L.sections) (t : M.sections) :
    @nonvanishingOpen Y.toRingedSpace _ _ (tensorProduct_isInvertible Y.presheaf
        (structureSheafRing Y.toRingedSpace).property L M)
        (tensorSections (X := Y.toRingedSpace) L M s t) =
      nonvanishingOpen (X := Y.toRingedSpace) L s ⊓ nonvanishingOpen (X := Y.toRingedSpace) M t :=
  Opens.ext (nonvanishingLocus_tensorSections (X := Y.toRingedSpace) L M s t)

/-- Let `M i` be finitely many invertible modules that have, for every point, a global section not
vanishing there. Then there is one such module `N` with the following property: a point in an affine
nonvanishing locus of a section of some `M i` lies in an affine nonvanishing locus of a section of
`N`. -/
private theorem exists_isInvertible_forall_affine_nonvanishing {Y : Scheme.{u}} {ι : Type*}
    (M : ι → Y.Modules) [hM : ∀ i, DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (M i)]
    (hgen : ∀ i (x : Y), ∃ s : (M i).sections,
      x ∈ nonvanishingOpen (X := Y.toRingedSpace) (M i) s)
    {S : Finset ι} (hS : S.Nonempty) :
    ∃ (N : Y.Modules) (_ : DCAG.SheafOfModules.IsInvertible Y.presheaf
        (structureSheafRing Y.toRingedSpace).property N),
      (∀ x : Y, ∃ s : N.sections, x ∈ nonvanishingOpen (X := Y.toRingedSpace) N s) ∧
      ∀ i ∈ S, ∀ t : (M i).sections,
        IsAffineOpen (nonvanishingOpen (X := Y.toRingedSpace) (M i) t) →
        ∀ x ∈ nonvanishingOpen (X := Y.toRingedSpace) (M i) t, ∃ s : N.sections,
          x ∈ nonvanishingOpen (X := Y.toRingedSpace) N s ∧
            IsAffineOpen (nonvanishingOpen (X := Y.toRingedSpace) N s) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    refine ⟨M i, hM i, hgen i, fun j hj t ht x hx ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨t, hx, ht⟩
  | cons i S hi hS ih =>
    obtain ⟨N, hN, hNgen, hNS⟩ := ih
    refine ⟨_, tensorProduct_isInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property
      (M i) N, fun x ↦ ?_, fun j hj t ht x hx ↦ ?_⟩
    · obtain ⟨s, hs⟩ := hgen i x
      obtain ⟨t, ht⟩ := hNgen x
      exact ⟨tensorSections (X := Y.toRingedSpace) (M i) N s t,
        (nonvanishingOpen_tensorSections (M i) N s t).ge ⟨hs, ht⟩⟩
    · obtain rfl | hj := Finset.mem_cons.mp hj
      · obtain ⟨s, hs⟩ := hNgen x
        refine ⟨tensorSections (X := Y.toRingedSpace) (M j) N t s,
          (nonvanishingOpen_tensorSections (M j) N t s).ge ⟨hx, hs⟩, ?_⟩
        rw [nonvanishingOpen_tensorSections]
        exact isAffineOpen_inf_nonvanishingOpen N s _ ht
      · obtain ⟨s, hs, hsa⟩ := hNS j hj t ht x hx
        obtain ⟨r, hr⟩ := hgen i x
        refine ⟨tensorSections (X := Y.toRingedSpace) (M i) N r s,
          (nonvanishingOpen_tensorSections (M i) N r s).ge ⟨hr, hs⟩, ?_⟩
        rw [nonvanishingOpen_tensorSections, inf_comm]
        exact isAffineOpen_inf_nonvanishingOpen (M i) r _ hsa

/-- An invertible module on a quasi-compact scheme is ample if every point lies in an affine
nonvanishing locus of one of its global sections. -/
private theorem isAmple_of_forall_affine_nonvanishing {Y : Scheme.{u}} [CompactSpace Y]
    (N : Y.Modules) [hN : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property N]
    (h : ∀ x : Y, ∃ s : N.sections, x ∈ nonvanishingOpen (X := Y.toRingedSpace) N s ∧
      IsAffineOpen (nonvanishingOpen (X := Y.toRingedSpace) N s)) :
    @IsAmple Y N hN := by
  have := hN
  refine (isAmple_iff Y N).mpr ⟨‹_›, fun x ↦ ⟨1, le_rfl, ?_⟩⟩
  obtain ⟨s, hs, hsa⟩ := h x
  let e := (TensorPower.tensorPowerOneIso Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property N).symm
  have hloc := nonvanishingLocus_sectionsMap Y.toRingedSpace e s
  refine ⟨_root_.SheafOfModules.sectionsMap e.hom s, hloc.ge hs, ?_⟩
  convert hsa using 1
  exact Opens.ext hloc

/-- Let `Y` be a quasi-compact scheme such that every point lies in an affine nonvanishing locus of
a global section of some globally generated invertible module. Then `Y` has an ample invertible
module. -/
@[stacks 09NC]
theorem exists_isAmple_of_globallyGenerated_affine_nonvanishing (Y : Scheme.{u}) [CompactSpace Y]
    (hcover : ∀ y : Y, ∃ (M : Y.Modules)
      (hM : DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
        (structureSheaf Y.toRingedSpace.sheaf).property M),
      Nonempty M.GeneratingSections ∧
        ∃ t : M.sections,
          y ∈ @DCAG.SheafOfModules.nonvanishingOpen
              Y.toLocallyRingedSpace.toRingedSpace _ M hM t ∧
            IsAffineOpen (@DCAG.SheafOfModules.nonvanishingOpen
              Y.toLocallyRingedSpace.toRingedSpace _ M hM t)) :
    ∃ (M : Y.Modules)
      (hM : DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
        (structureSheafRing Y.toRingedSpace).property M),
      @AlgebraicGeometry.Scheme.Modules.IsAmple Y M hM := by
  cases isEmpty_or_nonempty Y with
  | inl _ =>
    exact ⟨_root_.SheafOfModules.unit (structureSheafRing Y.toRingedSpace), inferInstance,
      (isAmple_iff _ _).mpr ⟨‹_›, fun y ↦ isEmptyElim y⟩⟩
  | inr _ =>
    choose M hM hgen t hmem haff using hcover
    replace hM (y : Y) : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (M y) := hM y
    have hgen' (y x : Y) : ∃ s : (M y).sections,
        x ∈ nonvanishingOpen (X := Y.toRingedSpace) (M y) s := by
      obtain ⟨g⟩ := hgen y
      obtain ⟨i, hi⟩ := exists_generatingSection_nonvanishing (M y) g x
      exact ⟨_, hi⟩
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
      (fun y : Y ↦ (nonvanishingOpen (X := Y.toRingedSpace) (M y) (t y) : Set Y))
      (fun y ↦ Opens.isOpen _) fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hmem y⟩
    have hSne : S.Nonempty := by
      obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (Classical.arbitrary Y)))
      exact ⟨y, hy⟩
    obtain ⟨N, hN, -, h⟩ := exists_isInvertible_forall_affine_nonvanishing M hgen' hSne
    refine ⟨N, _, isAmple_of_forall_affine_nonvanishing N fun x ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    exact h y hy (t y) (haff y) x hxy

/-- A Noetherian integral separated scheme of topological Krull dimension one has an ample
invertible module. -/
@[stacks 09ND]
theorem exists_isAmple_of_topologicalKrullDim_one (X : Scheme.{u})
    [IsNoetherian X] [IsIntegral X] [X.IsSeparated]
    (hdim : topologicalKrullDim X = 1) :
    ∃ (L : X.Modules)
      (hL : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L),
      @AlgebraicGeometry.Scheme.Modules.IsAmple X L hL := by
  refine exists_isAmple_of_globallyGenerated_affine_nonvanishing X fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hUne : U ≠ ⊥ := (Opens.ne_bot_iff_nonempty U).mpr ⟨x, hxU⟩
  have hgen : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.2 hxU
  obtain ⟨L, hL, s, hgenerated, hs⟩ :=
    AlgebraicGeometry.exists_isInvertible_generatingSections_nonvanishingOpen_eq X U hU hUne
      (finite_compl_of_ne_bot X hdim U hUne) (fun y _ ↦ inferInstance)
      fun y hy ↦ ringKrullDim_stalk_eq_one_of_ne_genericPoint X hdim fun h ↦ hy (h ▸ hgen)
  exact ⟨L, hL, hgenerated, s, hs ▸ hxU, hs ▸ hU⟩

end AlgebraicGeometry.Scheme.Modules

end
