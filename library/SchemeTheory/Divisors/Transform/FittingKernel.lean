/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/FittingKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.BlowUpChartCover.Cartier
public import SchemeTheory.Divisors.CartierAffineLocalConverse.Basic
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.Transform.InverseImageCentre
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# The kernel of an epimorphism onto a finite locally free module

An epimorphism of modules on a scheme with finite locally free target splits locally. If its source
is finitely presented and quasi-coherent, then its kernel is finitely presented.

## Main definitions

* `AlgebraicGeometry.kernelRetraction`: the retraction of the source of a split epimorphism onto its
  kernel.

## Main results

* `AlgebraicGeometry.exists_isSplitEpi_restrictFunctor_map`: the local splitting.
* `AlgebraicGeometry.isFinitePresentation_kernel_of_isFiniteLocallyFree`: the kernel is finitely
  presented.

## References

* [Stacks Project, Tag 0ESN](https://stacks.math.columbia.edu/tag/0ESN)
* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
* [Stacks Project, Tag 0H96](https://stacks.math.columbia.edu/tag/0H96)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u t

namespace AlgebraicGeometry

section Kernel

open Opposite

/-! ### Split epimorphisms -/

/-- If `G.map g` is a split epimorphism and `G ≅ H`, then `H.map g` is a split epimorphism. -/
theorem isSplitEpi_map_of_iso_functor {D E : Type*} [Category D] [Category E] {G H : D ⥤ E}
    (η : G ≅ H) {A B : D} (g : A ⟶ B) [IsSplitEpi (G.map g)] : IsSplitEpi (H.map g) :=
  IsSplitEpi.mk' ⟨η.inv.app B ≫ section_ (G.map g) ≫ η.hom.app A, by
    rw [Category.assoc, Category.assoc, ← η.hom.naturality g,
      ← Category.assoc (section_ (G.map g)), IsSplitEpi.id, Category.id_comp,
      η.inv_hom_id_app]⟩

/-- The retraction `1 - g ≫ s` of the source of a split epimorphism `g` with section `s` onto the
kernel of `g`. -/
noncomputable def kernelRetraction {D : Type*} [Category D] [Abelian D] {A B : D} (g : A ⟶ B)
    [IsSplitEpi g] : A ⟶ kernel g :=
  kernel.lift g (𝟙 A - g ≫ section_ g) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, IsSplitEpi.id g,
      Category.comp_id, sub_self])

/-- The composite of `kernelRetraction g` with the inclusion of the kernel is `1 - g ≫ s`. -/
theorem kernelRetraction_comp_kernelι {D : Type*} [Category D] [Abelian D] {A B : D} (g : A ⟶ B)
    [IsSplitEpi g] : kernelRetraction g ≫ kernel.ι g = 𝟙 A - g ≫ section_ g :=
  kernel.lift_ι _ _ _

/-- The morphism `kernelRetraction g` is a retraction of the inclusion of the kernel. -/
theorem kernelι_comp_kernelRetraction {D : Type*} [Category D] [Abelian D] {A B : D} (g : A ⟶ B)
    [IsSplitEpi g] : kernel.ι g ≫ kernelRetraction g = 𝟙 (kernel g) := by
  refine (cancel_mono (kernel.ι g)).1 ?_
  rw [Category.assoc, kernelRetraction_comp_kernelι, Category.id_comp, Preadditive.comp_sub,
    ← Category.assoc, kernel.condition, zero_comp, sub_zero, Category.comp_id]

/-- The kernel of a split epimorphism is isomorphic to the cokernel of its section. -/
private noncomputable def cokernelSectionIsoKernel {D : Type*} [Category D] [Abelian D]
    {A B : D} (g : A ⟶ B) [IsSplitEpi g] : cokernel (section_ g) ≅ kernel g := by
  have hsg : section_ g ≫ kernelRetraction g = 0 := by
    refine (cancel_mono (kernel.ι g)).1 ?_
    rw [Category.assoc, kernelRetraction_comp_kernelι, zero_comp, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, IsSplitEpi.id, Category.id_comp, sub_self]
  refine ⟨cokernel.desc _ _ hsg, kernel.ι g ≫ cokernel.π (section_ g), ?_, ?_⟩
  · refine (cancel_epi (cokernel.π (section_ g))).1 ?_
    rw [Category.comp_id, ← Category.assoc, cokernel.π_desc, ← Category.assoc,
      kernelRetraction_comp_kernelι, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      cokernel.condition, comp_zero, sub_zero]
  · rw [Category.assoc, cokernel.π_desc, kernelι_comp_kernelRetraction]

/-! ### Morphisms from a free module on a site -/

section Site

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  [∀ Z : C, HasSheafify (J.over Z) AddCommGrpCat.{t}]
  [∀ Z : C, (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- The restriction of the unit module over `W` along `V ⟶ W` is the unit module over `V`. -/
private def overMapUnitIso {W V : C} (g : V ⟶ W) :
    SheafOfModules.unit (R.over V) ≅
      (SheafOfModules.overMap R g).obj (SheafOfModules.unit (R.over W)) :=
  Iso.refl _

omit [Limits.HasPullbacks C] in
/-- The sections given by the image under a functor `F` of a morphism from a free module are the
images under `F` of the sections given by the morphism. -/
private lemma freeHomEquiv_mapFreeIso_comp {W V : C} {N : _root_.SheafOfModules.{t} R}
    {ι : Type t}
    (F : _root_.SheafOfModules.{t} (R.over W) ⥤ _root_.SheafOfModules.{t} (R.over V))
    (η : SheafOfModules.unit (R.over V) ≅ F.obj (SheafOfModules.unit (R.over W)))
    (e : SheafOfModules.free ι ⟶ N.over W) (φ : F.obj (N.over W) ⟶ N.over V) (j : ι)
    [PreservesColimitsOfShape (Discrete ι) F] :
    (N.over V).freeHomEquiv ((SheafOfModules.mapFreeIso F ι η).hom ≫ F.map e ≫ φ) j =
      (N.over V).unitHomEquiv (η.hom ≫ F.map (SheafOfModules.ιFree j ≫ e) ≫ φ) := by
  change (N.over V).unitHomEquiv
    (SheafOfModules.ιFree j ≫ (SheafOfModules.mapFreeIso F ι η).hom ≫ F.map e ≫ φ) = _
  rw [← Category.assoc, SheafOfModules.ιFree_mapFreeIso_hom]
  simp only [Category.assoc, Functor.map_comp]

omit [Limits.HasPullbacks C] in
/-- A morphism from a free module over `V` lifts through `f` if the sections that it gives lift. -/
private lemma exists_lift_free_over {M N : _root_.SheafOfModules.{t} R} (f : M ⟶ N) {V : C}
    {ι : Type t} (α : SheafOfModules.free ι ⟶ N.over V) (m : ι → M.val.obj (op V))
    (hm : ∀ j, f.val.app (op V) (m j) =
      ((N.over V).freeHomEquiv α j).val (op (Over.mk (𝟙 V)))) :
    ∃ β : SheafOfModules.free ι ⟶ M.over V, β ≫ f.over V = α := by
  refine ⟨(M.over V).freeHomEquiv.symm fun j ↦
    PresheafOfModules.sectionsMk (fun Z ↦ M.val.map Z.unop.hom.op (m j)) (by
      intro Z Z' k
      change M.val.map k.unop.left.op (M.val.map Z.unop.hom.op (m j)) = _
      rw [← M.val.map_comp_apply, ← op_comp, Over.w]), ?_⟩
  rw [SheafOfModules.freeHomEquiv_symm_comp]
  refine (N.over V).freeHomEquiv.symm_apply_eq.2 (funext fun j ↦ ?_)
  refine PresheafOfModules.sections_ext _ _ fun Z ↦ ?_
  change f.val.app (op Z.unop.left) (M.val.map Z.unop.hom.op (m j)) = _
  rw [PresheafOfModules.naturality_apply, hm j]
  exact ((N.over V).freeHomEquiv α j).property
    (Over.homMk Z.unop.hom (by simp) : Z.unop ⟶ Over.mk (𝟙 V)).op

/-- The restriction of a morphism from a free module over `W` along `V ⟶ W`. -/
private noncomputable def restrictFreeHom {W V : C} (g : V ⟶ W)
    {N : _root_.SheafOfModules.{t} R} {ι : Type t}
    (e : SheafOfModules.free ι ⟶ N.over W) :
    SheafOfModules.free ι ⟶ N.over V :=
  (SheafOfModules.mapFreeIso (SheafOfModules.overMap R g) ι (overMapUnitIso g)).hom ≫
    (SheafOfModules.overMap R g).map e ≫ ((SheafOfModules.overFunctorMap R g).app N).hom

/-- The definition of `restrictFreeHom`. -/
private lemma restrictFreeHom_eq {W V : C} (g : V ⟶ W)
    {N : _root_.SheafOfModules.{t} R} {ι : Type t}
    (e : SheafOfModules.free ι ⟶ N.over W) :
    restrictFreeHom g e =
      (SheafOfModules.mapFreeIso (SheafOfModules.overMap R g) ι (overMapUnitIso g)).hom ≫
        (SheafOfModules.overMap R g).map e ≫
        ((SheafOfModules.overFunctorMap R g).app N).hom := rfl

/-- The restriction of an isomorphism from a free module is an isomorphism. -/
private instance isIso_restrictFreeHom {W V : C} (g : V ⟶ W)
    {N : _root_.SheafOfModules.{t} R} {ι : Type t}
    (e : SheafOfModules.free ι ⟶ N.over W) [IsIso e] :
    IsIso (restrictFreeHom g e) := by
  rw [restrictFreeHom_eq]
  infer_instance

/-- The sections given by `restrictFreeHom g e` are the restrictions of the sections given by `e`.
-/
private lemma restrictFreeHom_val {W V : C} (g : V ⟶ W)
    {N : _root_.SheafOfModules.{t} R} {ι : Type t}
    (e : SheafOfModules.free ι ⟶ N.over W) (j : ι) (Z : (Over V)ᵒᵖ) :
    ((N.over V).freeHomEquiv (restrictFreeHom g e) j).val Z =
      ((N.over W).freeHomEquiv e j).val (op (Over.mk (Z.unop.hom ≫ g))) :=
  congrArg (fun s ↦ s.val Z) (freeHomEquiv_mapFreeIso_comp _ (overMapUnitIso g) e _ j)

/-- Let `e` be a basis of `N` over `W` and `V ⟶ W` a morphism over which the sections of the basis
lift through `f : M ⟶ N`. Then `f` splits over `V`. -/
lemma isSplitEpi_over_of_lift {M N : _root_.SheafOfModules.{t} R} (f : M ⟶ N)
    {W V : C} (g : V ⟶ W) {ι : Type t}
    (e : SheafOfModules.free ι ⟶ N.over W) [IsIso e] (m : ι → M.val.obj (op V))
    (hm : ∀ j, f.val.app (op V) (m j) =
      N.val.map g.op (((N.over W).freeHomEquiv e j).val (op (Over.mk (𝟙 W))))) :
    IsSplitEpi (f.over V) := by
  obtain ⟨β, hβ⟩ : ∃ β : SheafOfModules.free ι ⟶ M.over V,
      β ≫ f.over V = restrictFreeHom g e := by
    refine exists_lift_free_over f _ m fun j ↦ ?_
    rw [hm j, restrictFreeHom_val]
    exact ((N.over W).freeHomEquiv e j).property
      (Over.homMk g (by simp) :
        Over.mk ((Over.mk (𝟙 V)).hom ≫ g) ⟶ Over.mk (𝟙 W)).op
  exact IsSplitEpi.mk' ⟨inv (restrictFreeHom g e) ≫ β, by
    rw [Category.assoc, hβ, IsIso.inv_hom_id]⟩

end Site

/-! ### The local splitting -/

variable {Y : Scheme.{u}} {M N : Y.Modules}

/-- A section of the target of an epimorphism of modules lifts on a neighborhood of each point. -/
private lemma exists_le_lift_section (f : M ⟶ N) [Epi f] (W : Y.Opens)
    (t : N.val.obj (op W)) (y : Y) (hy : y ∈ W) :
    ∃ (V : Y.Opens) (hVW : V ≤ W), y ∈ V ∧ ∃ s : M.val.obj (op V),
      f.val.app (op V) s = N.val.map (homOfLE hVW).op t := by
  obtain ⟨S, hS, hlift⟩ := @DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
    _ _ _ Y.ringCatSheaf _ _ M N f ‹_› W t
  obtain ⟨V, i, hi, hyV⟩ := (Opens.mem_grothendieckTopology _).1 hS y hy
  obtain ⟨s, hsf⟩ := hlift i hi
  exact ⟨V, leOfHom i, hyV, s, hsf⟩

/-- Finitely many sections of the target of an epimorphism of modules lift on a common neighborhood
of each point. -/
private lemma exists_le_lift_sections (f : M ⟶ N) [Epi f] {ι : Type u} [Finite ι] (W : Y.Opens)
    (t : ι → N.val.obj (op W)) (y : Y) (hy : y ∈ W) :
    ∃ (V : Y.Opens) (hVW : V ≤ W), y ∈ V ∧ ∃ s : ι → M.val.obj (op V),
      ∀ i, f.val.app (op V) (s i) = N.val.map (homOfLE hVW).op (t i) := by
  classical
  choose V hVW hyV s hs using fun i ↦ exists_le_lift_section f W (t i) y hy
  have hZV (i : ι) : W ⊓ ⨅ j, V j ≤ V i := inf_le_right.trans (iInf_le _ i)
  refine ⟨W ⊓ ⨅ j, V j, inf_le_left, ⟨hy, ?_⟩,
    fun i ↦ M.val.map (homOfLE (hZV i)).op (s i), fun i ↦ ?_⟩
  · change y ∈ ((⨅ j, V j : Y.Opens) : Set Y)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hyV
  · refine Eq.trans (PresheafOfModules.naturality_apply f.val (homOfLE (hZV i)).op (s i)) ?_
    rw [hs i]
    exact (N.val.map_comp_apply (homOfLE (hVW i)).op (homOfLE (hZV i)).op (t i)).symm

/-- An epimorphism of modules splits near each point of an open on which its target is finite free.
-/
private lemma exists_isSplitEpi_over (f : M ⟶ N) [Epi f] {W : Y.Opens} {ι : Type u} [Finite ι]
    (e : SheafOfModules.free ι ⟶ N.over W) [IsIso e] (y : Y) (hy : y ∈ W) :
    ∃ V : Y.Opens, y ∈ V ∧ IsSplitEpi (f.over V) := by
  obtain ⟨V, hVW, hyV, m, hm⟩ := exists_le_lift_sections f W
    (fun j ↦ ((N.over W).freeHomEquiv e j).val (op (Over.mk (𝟙 W)))) y hy
  exact ⟨V, hyV, isSplitEpi_over_of_lift f (homOfLE hVW) e m hm⟩

/-- An epimorphism of modules on a scheme with finite locally free target splits on a neighborhood
of each point. -/
theorem exists_isSplitEpi_restrictFunctor_map (f : M ⟶ N) [Epi f]
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} N] (y : Y) :
    ∃ V : Y.Opens, y ∈ V ∧ IsSplitEpi ((Scheme.Modules.restrictFunctor V.ι).map f) := by
  obtain ⟨q, hfree, hfin⟩ :=
    SheafOfModules.IsFiniteLocallyFree.exists_isFiniteLocallyFreeData (M := N)
  obtain ⟨i, hi⟩ := ((_root_.Opens.coversTop_iff Y q.X).mp q.coversTop).exists_mem y
  have : IsIso (q.generators i).π := hfree.isIso i
  have : Finite (q.generators i).I := (hfin.isFiniteType i).finite
  obtain ⟨V, hyV, hsplit⟩ := exists_isSplitEpi_over f (q.generators i).π y hi
  refine ⟨V, hyV, ?_⟩
  have := hsplit
  exact @isSplitEpi_map_of_iso_functor _ _ _ _ _ _ (Scheme.Modules.overFunctorEquiv V) _ _ f
    (inferInstanceAs (IsSplitEpi ((Scheme.Modules.overEquiv V).functor.map (f.over V))))

/-! ### Finite presentation of the kernel -/

/-- Let `f : M ⟶ N` split on an open `V`, with `M` finitely presented and `N` of finite type. Then
the kernel of `f` is finitely presented on `V`. -/
private lemma isFinitePresentation_restrict_kernel_of_isSplitEpi (f : M ⟶ N)
    [M.IsFinitePresentation] [SheafOfModules.IsFiniteType.{u, u, u} N] (V : Y.Opens)
    (hsplit : IsSplitEpi ((Scheme.Modules.restrictFunctor V.ι).map f)) :
    ((kernel f).restrict V.ι).IsFinitePresentation := by
  have := hsplit
  have hM : (M.restrict V.ι).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M).symm
      (@DCAG.SheafOfModules.modulePullback_isFinitePresentation _ _
        V.ι.toLRSHom.toShHom M ‹_›)
  have hNp : SheafOfModules.IsFiniteType.{u, u, u} ((Scheme.Modules.pullback V.ι).obj N) :=
    @SheafOfModules.pullback_isFiniteType _ _ V.ι.toLRSHom.toShHom N ‹_›
  have hN : SheafOfModules.IsFiniteType.{u, u, u} (N.restrict V.ι) :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app N).symm
  have hck :
      (cokernel (section_ ((Scheme.Modules.restrictFunctor V.ι).map f))).IsFinitePresentation :=
    DCAG.SheafOfModules.isFinitePresentation_cokernel _
  exact (SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso
    (cokernelSectionIsoKernel ((Scheme.Modules.restrictFunctor V.ι).map f) ≪≫
      (PreservesKernel.iso (Scheme.Modules.restrictFunctor V.ι) f).symm) hck

/-- The kernel of an epimorphism from a finitely presented quasi-coherent module onto a finite
locally free one is finitely presented. -/
theorem isFinitePresentation_kernel_of_isFiniteLocallyFree (f : M ⟶ N) [Epi f]
    [M.IsFinitePresentation] [M.IsQuasicoherent]
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} N] : (kernel f).IsFinitePresentation := by
  classical
  have hb : DCAG.FiniteLocallyFree.IsFiniteLocallyFree (R := Y.ringCatSheaf) N :=
    ⟨SheafOfModules.IsFiniteLocallyFree.exists_isFiniteLocallyFreeData⟩
  have hN : SheafOfModules.IsFiniteType.{u, u, u} N :=
    DCAG.FiniteLocallyFree.isFiniteType (h := hb) N
  have hNq : N.IsQuasicoherent := by
    obtain ⟨q, hq, -⟩ :=
      SheafOfModules.IsFiniteLocallyFree.exists_isFiniteLocallyFreeData (M := N)
    have := hq
    exact q.quasiCoherentData.isQuasicoherent
  have : (kernel f).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel f
  choose V hyV hsplit using fun y : Y ↦ exists_isSplitEpi_restrictFunctor_map f y
  refine isFinitePresentation_of_isOpenCover (kernel f) V ?_
    fun y ↦ isFinitePresentation_restrict_kernel_of_isSplitEpi f (V y) (hsplit y)
  exact eq_top_iff.mpr fun y _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨y, hyV y⟩

end Kernel

end AlgebraicGeometry

end
