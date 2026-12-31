/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/Proper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafSections
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SectionRings
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBundle.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymmetricSituation.DegreeOneGeneration

/-!
# Properness of a projective bundle

Let `E` be a finite locally free module on a scheme `X`. The projection of the projective bundle of
`E` is proper. The symmetric algebra of `E` has the structure sheaf in degree zero and is generated
in degree one by `E`, which is spanned by finitely many sections on the affine opens of a cover of
`X`.

## Main results

* `AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isFiniteLocallyFree`: a finite locally free
  module is quasi-coherent.
* `AlgebraicGeometry.SheafOfModules.exists_affineOpen_finset_span`: a finite locally free module is
  spanned by finitely many sections on an affine neighborhood of each point.
* `DCAG.RelativeProj.Situation.isProper_relativeProjToBase_of_cover`: properness of a relative
  `Proj` is checked on an affine open cover.
* `DCAG.RelativeProj.isProper_projectiveBundleToBase`: the projective bundle of a finite locally
  free module is proper.

## References

* [Stacks Project, Tag 0800](https://stacks.math.columbia.edu/tag/0800)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TopologicalSpace DirectSum

universe v u w

/-! ### The unit of the symmetric algebra -/

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

/-- The isomorphism of the degree zero part of the symmetric algebra of a presheaf of modules with
the ring maps the unit to `1`. -/
theorem symmetricAlgebraPieceZeroIso_hom_one (W : Cᵒᵖ) :
    Hom.app (symmetricAlgebraPieceZeroIso F).hom W ((symPowIntOne F).eval W) =
      (1 : (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj W) := by
  change SymmetricAlgebra.algebraMapInv
      (1 : SymmetricAlgebra ((O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj W) (F.obj W)) = 1
  exact map_one _

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- The isomorphism `Sym⁰(F) ≅ O` maps the unit to `1`. -/
theorem sheafifiedSymmetricPieceZeroIso_one (W : Cᵒᵖ) :
    (sheafifiedSymmetricPieceZeroIso J F).hom.val.app W
        ((sheafifiedSymmetricAlgebra J F).one.eval W) =
      (1 : (toRingCat J Osharp).obj.obj W) := by
  refine (PresheafOfModules.sheafifyCounitIso_map_comp_apply (𝟙 (toRingCat J Osharp).obj)
    (SheafOfModules.unit (toRingCat J Osharp))
    (PresheafOfModules.symmetricAlgebraPieceZeroIso F.val).hom W
    ((PresheafOfModules.symPowIntOne F.val).eval W)).trans ?_
  exact PresheafOfModules.symmetricAlgebraPieceZeroIso_hom_one F.val W

end SheafOfModules

/-! ### Finitely many spanning sections -/

namespace AlgebraicGeometry.SheafOfModules

variable {X : Scheme.{u}}

/-- An isomorphism of sheaves of modules undoes its inverse on sections. -/
private theorem app_hom_app_inv_apply {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} {M N : _root_.SheafOfModules R} (e : M ≅ N) (W : Cᵒᵖ)
    (y : N.val.obj W) : e.hom.val.app W (e.inv.val.app W y) = y :=
  (by rw [e.inv_hom_id]; rfl : (e.inv ≫ e.hom).val.app W y = y)

/-- If the sections over `V` of a module are spanned by finitely many of them, then so are those of
an isomorphic module. -/
theorem exists_finset_span_of_iso {M N : X.Modules} (e : M ≅ N) (V : X.Opens)
    (g : Finset (N.val.obj (op V)))
    (hg : Submodule.span (X.ringCatSheaf.obj.obj (op V)) (g : Set (N.val.obj (op V))) = ⊤) :
    ∃ g' : Finset (M.val.obj (op V)),
      Submodule.span (X.ringCatSheaf.obj.obj (op V)) (g' : Set (M.val.obj (op V))) = ⊤ := by
  classical
  refine ⟨g.image fun y ↦ e.inv.val.app (op V) y, top_unique fun x _ ↦ ?_⟩
  have key : ∀ y ∈ Submodule.span (X.ringCatSheaf.obj.obj (op V)) (g : Set (N.val.obj (op V))),
      e.inv.val.app (op V) y ∈ Submodule.span (X.ringCatSheaf.obj.obj (op V))
        ((g.image fun y ↦ e.inv.val.app (op V) y : Finset (M.val.obj (op V))) :
          Set (M.val.obj (op V))) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        exact Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_coe.mp hz, rfl⟩))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  exact app_hom_app_inv_apply e.symm (op V) x ▸ key _ (hg ▸ trivial)

/-- If `E` is free over `W` on finitely many sections, then its sections over an open `V ≤ W` are
spanned by finitely many of them. -/
theorem exists_finset_span_of_generatingSections (E : X.Modules) (W V : X.Opens) (hV : V ≤ W)
    (σ : (E.over W).GeneratingSections) [Finite σ.I] [IsIso σ.π] :
    ∃ g : Finset (E.val.obj (op V)),
      Submodule.span (X.ringCatSheaf.obj.obj (op V)) (g : Set (E.val.obj (op V))) = ⊤ := by
  classical
  have : Fintype σ.I := Fintype.ofFinite σ.I
  refine ⟨Finset.image
    (fun i : σ.I ↦ ((σ.s i).eval (op (Over.mk (homOfLE hV))) : E.val.obj (op V)))
    Finset.univ, ?_⟩
  refine top_unique fun x _ ↦ ?_
  obtain ⟨a, ha⟩ := DCAG.SheafOfModules.exists_eq_sum_smul_freeHomEquiv σ.π
    (op (Over.mk (homOfLE hV)))
    ((asIso σ.π).inv.val.app (op (Over.mk (homOfLE hV))) x)
  replace ha := ha.trans (app_hom_app_inv_apply (asIso σ.π) (op (Over.mk (homOfLE hV))) x)
  have hmem : ∀ i : σ.I,
      ((E.over W).freeHomEquiv σ.π i).eval (op (Over.mk (homOfLE hV))) ∈
        Submodule.span (X.ringCatSheaf.obj.obj (op V))
          ((Finset.image
            (fun i : σ.I ↦ ((σ.s i).eval (op (Over.mk (homOfLE hV))) : E.val.obj (op V)))
            Finset.univ : Finset (E.val.obj (op V))) : Set (E.val.obj (op V))) := by
    intro i
    refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, ?_⟩))
    rw [Equiv.apply_symm_apply]
  rw [← ha]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i)

/-- A finite locally free module on a scheme is quasi-coherent. -/
instance isQuasicoherent_of_isFiniteLocallyFree (E : X.Modules)
    [h : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] : E.IsQuasicoherent := by
  obtain ⟨q, hq, -⟩ := h.exists_isFiniteLocallyFreeData
  let _ : q.IsLocallyFreeData := hq
  exact q.quasiCoherentData.isQuasicoherent

/-- Every point has an affine neighborhood on which a finite locally free module is spanned by
finitely many sections. -/
theorem exists_affineOpen_finset_span (E : X.Modules)
    [h : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] (x : ↥X) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Finset (E.val.obj (op V.1)),
      Submodule.span (X.ringCatSheaf.obj.obj (op V.1)) (g : Set (E.val.obj (op V.1))) = ⊤ := by
  obtain ⟨q, hq, hqf⟩ := h.exists_isFiniteLocallyFreeData
  have hcover : ⨆ i, q.X i = ⊤ := (Opens.coversTop_iff X.carrier q.X).mp q.coversTop
  have hx : x ∈ ⨆ i, q.X i := hcover ▸ trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hi (q.X i).2
  have _ : IsIso (q.generators i).π := hq.isIso i
  have _ : Finite (q.generators i).I := (hqf.isFiniteType i).finite
  exact ⟨⟨V, hV⟩, hxV,
    exists_finset_span_of_generatingSections E (q.X i) V hVW (q.generators i)⟩

end AlgebraicGeometry.SheafOfModules

/-! ### Properness of a relative `Proj` from a cover of the base -/

namespace DCAG.RelativeProj

variable {S : Scheme.{u}} {A σ : S.affineOpens → Type u} [∀ U, CommRing (A U)]
  [∀ U, SetLike (σ U) (A U)] [∀ U, AddSubgroupClass (σ U) (A U)]
  {𝒜 : ∀ U, ℕ → σ U} [∀ U, GradedRing (𝒜 U)]

namespace Data

variable (d : Data 𝒜)

/-- A property that is local at the target holds for the structure morphism of a relative `Proj` if
it holds for the charts over the opens of an affine cover. -/
theorem prop_toBase_of_cover (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {ι : Type*} (V : ι → S.affineOpens) (hV : ⨆ i, (V i : S.Opens) = ⊤)
    (h : ∀ i, P (chartToOpen 𝒜 (V i) (d.base (V i)))) : P d.toBase := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) (fun i ↦ ((V i : S.Opens))) hV]
  exact fun i ↦ (d.prop_morphismRestrict_iff P (V i)).mpr (h i)

/-- The structure morphism of a relative `Proj` is proper if, over the opens of an affine cover, the
degree zero part is the ring of the base and the graded ring is of finite type over it. -/
theorem isProper_toBase_of_cover {ι : Type*} (V : ι → S.affineOpens)
    (hV : ⨆ i, (V i : S.Opens) = ⊤) (hb : ∀ i, IsIso (d.base (V i)))
    (hft : ∀ i, Algebra.FiniteType (𝒜 (V i) 0) (A (V i))) : IsProper d.toBase :=
  d.prop_toBase_of_cover @IsProper V hV fun i ↦
    have := hb i
    have := hft i
    (prop_chartToOpen_iff 𝒜 @IsProper (V i) (d.base (V i))).mpr inferInstance

end Data

/-! ### Section rings of finite type -/

namespace Situation

variable (s : Situation.{u})

/-- If finitely many sections span the sections of degree one over `U`, then they generate an
algebra over the degree zero part that contains the degree one part. -/
theorem sectionRingGrading_one_le_adjoin (U : s.base.Opens) (g : Finset (s.sectionPieces U 1))
    (hg : Submodule.span (s.base.ringCatSheaf.obj.obj (op U))
      (g : Set (s.sectionPieces U 1)) = ⊤) :
    (s.sectionRingGrading U 1 : Set (s.sectionRing U)) ⊆
      (Algebra.adjoin (s.sectionRingGrading U 0)
        ((fun x : s.sectionPieces U 1 ↦ DirectSum.of (s.sectionPieces U) 1 x) ''
          (g : Set (s.sectionPieces U 1))) : Set (s.sectionRing U)) := by
  rintro z ⟨x, rfl⟩
  have hx : x ∈ Submodule.span (s.base.ringCatSheaf.obj.obj (op U))
      (g : Set (s.sectionPieces U 1)) := hg ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | add y w _ _ ihy ihw => rw [map_add]; exact Subalgebra.add_mem _ ihy ihw
  | smul r y _ ih =>
      have h0 : s.sectionRingBaseMap U r ∈
          Algebra.adjoin (s.sectionRingGrading U 0)
            ((fun x : s.sectionPieces U 1 ↦ DirectSum.of (s.sectionPieces U) 1 x) ''
              (g : Set (s.sectionPieces U 1))) :=
        Subalgebra.algebraMap_mem _
          (⟨s.sectionRingBaseMap U r, sectionRingBaseMap_mem_zero s U r⟩ :
            s.sectionRingGrading U 0)
      rw [← sectionRingBaseMap_mul_of s U 1 r y]
      exact Subalgebra.mul_mem _ h0 ih

/-- The section ring over `U` is of finite type over its degree zero part if it is generated in
degree one and finitely many sections span the sections of degree one. -/
theorem finiteType_sectionRing_of_adjoin_eq_top (U : s.base.Opens)
    (hadjoin : Algebra.adjoin (s.sectionRingGrading U 0)
      (s.sectionRingGrading U 1 : Set (s.sectionRing U)) = ⊤)
    (g : Finset (s.sectionPieces U 1))
    (hg : Submodule.span (s.base.ringCatSheaf.obj.obj (op U))
      (g : Set (s.sectionPieces U 1)) = ⊤) :
    Algebra.FiniteType (s.sectionRingGrading U 0) (s.sectionRing U) := by
  classical
  refine ⟨⟨g.image fun x ↦ DirectSum.of (s.sectionPieces U) 1 x, ?_⟩⟩
  rw [Finset.coe_image]
  refine top_unique ?_
  rw [← hadjoin]
  exact Algebra.adjoin_le (sectionRingGrading_one_le_adjoin s U g hg)

/-- The relative `Proj` of a situation is proper over the base if, over the opens of an affine
cover, the degree zero part is the ring of the base and the section ring is of finite type over it.
-/
theorem isProper_relativeProjToBase_of_cover {ι : Type*} (V : ι → s.base.affineOpens)
    (hV : ⨆ i, (V i : s.base.Opens) = ⊤)
    (hb : ∀ i, IsIso (sectionRingZeroMap s (V i).1))
    (hft : ∀ i, Algebra.FiniteType (s.sectionRingGrading (V i).1 0) (s.sectionRing (V i).1)) :
    IsProper (relativeProjToBase s) :=
  (chartData s).isProper_toBase_of_cover V hV hb hft

end Situation

/-! ### The projective bundle of a finite locally free module -/

variable (X : Scheme.{u}) (E : X.Modules)

/-- The degree zero part of the section ring of `Sym(E)` over an open `U` is the ring of functions
on `U`. -/
theorem isIso_sectionRingZeroMap_symmetricSituationOfQuasicoherent [E.IsQuasicoherent]
    (U : X.Opens) :
    IsIso (Situation.sectionRingZeroMap (symmetricSituationOfQuasicoherent X E) U) :=
  (symmetricSituationOfQuasicoherent X E).isIso_sectionRingZeroMap U
    ((symmetricSituationOfQuasicoherent X E).bijective_smul_one_of_isoUnit
      (SheafOfModules.sheafifiedSymmetricPieceZeroIso (Opens.grothendieckTopology ↥X) E)
      (fun W ↦ SheafOfModules.sheafifiedSymmetricPieceZeroIso_one
        (Opens.grothendieckTopology ↥X) E W) U)

/-- If the sections of `E` over `U` are spanned by finitely many of them, then so are the sections
of degree one of `Sym(E)`. -/
theorem exists_finset_span_sectionPieces_one [E.IsQuasicoherent] (U : X.Opens)
    (h : ∃ g : Finset (E.val.obj (op U)),
      Submodule.span (X.ringCatSheaf.obj.obj (op U)) (g : Set (E.val.obj (op U))) = ⊤) :
    ∃ g : Finset ((symmetricSituationOfQuasicoherent X E).sectionPieces U 1),
      Submodule.span
          ((symmetricSituationOfQuasicoherent X E).base.ringCatSheaf.obj.obj (op U))
        (g : Set ((symmetricSituationOfQuasicoherent X E).sectionPieces U 1)) = ⊤ :=
  let ⟨g, hg⟩ := h
  AlgebraicGeometry.SheafOfModules.exists_finset_span_of_iso
    (SheafOfModules.sheafifiedSymmetricPieceOneIso (Opens.grothendieckTopology ↥X) E) U g hg

/-- The projection of the projective bundle of a finite locally free module is proper. -/
@[stacks 0800 "proper, for the projective bundle of a finite locally free module"]
theorem isProper_projectiveBundleToBase
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] :
    IsProper (projectiveBundleToBase X E) := by
  classical
  set T : Set X.affineOpens := {V | ∃ g : Finset (E.val.obj (op V.1)),
    Submodule.span (X.ringCatSheaf.obj.obj (op V.1)) (g : Set (E.val.obj (op V.1))) = ⊤} with hT
  have hcover : ⨆ V : T, (V.1.1 : X.Opens) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨V, hxV, hV⟩ :=
      AlgebraicGeometry.SheafOfModules.exists_affineOpen_finset_span E x
    exact Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩
  refine (symmetricSituationOfQuasicoherent X E).isProper_relativeProjToBase_of_cover
    (fun V : T ↦ V.1) hcover
    (fun V ↦ isIso_sectionRingZeroMap_symmetricSituationOfQuasicoherent X E V.1.1)
    fun V ↦ ?_
  obtain ⟨g, hg⟩ := exists_finset_span_sectionPieces_one X E V.1.1 V.2
  exact (symmetricSituationOfQuasicoherent X E).finiteType_sectionRing_of_adjoin_eq_top V.1.1
    (adjoin_sectionRingGrading_one_eq_top_symmetricSituationOfQuasicoherent X E V.1.1 V.1.2) g hg

end DCAG.RelativeProj

end
