/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedChartZariskiIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.KernelIdealSheafIsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartZariskiIdealSubmodule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleFinitePresentation
public import SchemeTheory.Schemes.IdealSheafSpelling

/-!
# The Zariski restriction of the kernel ideal sheaf of a represented morphism

Let `j : R ⟶ V` be a morphism of a big fppf category over `S`, and let `𝓘` be the kernel ideal sheaf
of the morphism of algebraic spaces `yoneda.obj R ⟶ yoneda.obj V` which `j` represents.  The
identity of `yoneda.obj V` is an étale chart of it, and `𝓘` restricts along that chart to a
submodule of `𝒪_V` on the small Zariski site of the scheme `V`.  Its ideal of sections over an open
`W` is the kernel of the ring map which `j` induces there.  When `j` is a closed immersion, `𝓘` is
the defining ideal sheaf of the closed subspace which `j` cuts out, and its restriction is the ideal
sheaf of `j`.

## Main results

* `AlgebraicGeometry.mem_ker_Γ_map_iff_mem_ker_app_of_isPullback`: for a fibre product of `f` with
  an open immersion `W.ι`, the kernel of the projection to `W` on global sections is the kernel of
  `f.app W`.
* `AlgebraicGeometry.Space.openChartIdeal_kernelIdealSheaf_selfChart`: the ideal which the open `W`
  inherits from the kernel ideal sheaf is the kernel of `j.app W`.
* `AlgebraicGeometry.Space.chartZariskiIdealSheafSelfChartIsoIdealSheaf`: the restriction of the
  defining ideal sheaf of a closed immersion `j` is the ideal sheaf of `j`.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### The scheme-level step -/

/-- **A regular function on an open `W` of `Y` is killed by the projection of any fibre product
of `W ⟶ Y` with `f : X ⟶ Y` exactly when it is killed by `f` on sections over `W`.** -/
theorem Γ_map_topIso_inv_eq_zero_iff_of_isPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens)
    {Q : Scheme.{u}} (q : Q ⟶ W.toScheme) (p : Q ⟶ X) (hpb : IsPullback q p W.ι f)
    (r : Γ(Y, W)) :
    (Scheme.Γ.map q.op).hom (W.topIso.inv.hom r) = 0 ↔ (f.app W).hom r = 0 := by
  let e := hpb.isoIsPullback _ _ (isPullback_morphismRestrict f W)
  let ψ : Γ(X, f ⁻¹ᵁ W) ≅ Γ(Q, ⊤) := (f ⁻¹ᵁ W).topIso.symm ≪≫ Scheme.Γ.mapIso e.op
  have h : W.topIso.inv ≫ Scheme.Γ.map q.op = f.app W ≫ ψ.hom := by
    rw [← hpb.isoIsPullback_hom_fst _ _ (isPullback_morphismRestrict f W), op_comp,
      Functor.map_comp]
    exact (reassoc_of% topIso_inv_comp_Γ_map_morphismRestrict f W) _
  have hr : (Scheme.Γ.map q.op).hom (W.topIso.inv.hom r) = ψ.hom.hom ((f.app W).hom r) :=
    ConcreteCategory.congr_hom h r
  exact (iff_of_eq (congrArg (· = 0) hr)).trans
    (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso ψ.hom).1)

/-- In a fibre product of `f : X ⟶ Y` with the inclusion of an open `W`, a global function `a` on
`W` lies in the kernel of the projection to `W` exactly when the section of `𝒪_Y` over `W` that it
is lies in the kernel of `f.app W`. -/
theorem mem_ker_Γ_map_iff_mem_ker_app_of_isPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens)
    {Q : Scheme.{u}} (q : Q ⟶ W.toScheme) (p : Q ⟶ X) (hpb : IsPullback q p W.ι f)
    (r : Γ(Y, W)) (a : Γ(W.toScheme, ⊤)) (ha : a = W.topIso.inv.hom r) :
    (a ∈ RingHom.ker (Scheme.Γ.map q.op).hom) ↔ r ∈ RingHom.ker (f.app W).hom := by
  subst ha
  exact Γ_map_topIso_inv_eq_zero_iff_of_isPullback f W q p hpb r

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The comparison of scalars at a chart is the comparison of `topIso` -/

/-- **The comparison of scalars of the chart sections identification is the inverse of
`AlgebraicGeometry.Scheme.Opens.topIso`, on elements.** -/
theorem chartSectionsRingHom_apply_eq_topIso_inv (X : AlgebraicSpaces B S hS)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) (r : Γ(chartScheme A, W)) :
    chartSectionsRingHom B S hS X A W r = W.topIso.inv.hom r :=
  (congrArg (fun y ↦ W.topIso.inv.hom y)
      (openChartTopRingHom_chartSectionsRingHom B S hS X A W r)).symm.trans
    (W.topIso.hom_inv_id_apply _)

/-! ### The representability square at a Zariski open of the representing scheme -/

variable (V : BigFppfOver B S hS)

/-- **The morphism of schemes underlying the structure morphism of the étale chart which a
Zariski open of the representing scheme cuts out is the inclusion of that open.** -/
theorem toScheme_map_yonedaEquiv_openChart_selfChart
    (W : (chartScheme (selfChart B S hS V)).Opens) :
    (BigFppfOver.toScheme B S hS).map
        (yonedaEquiv (openChart B S hS (yoneda.obj V) (selfChart B S hS V) W).1.hom) =
      W.ι :=
  (congrArg (fun m ↦ (BigFppfOver.toScheme B S hS).map m)
      (((congrArg (fun z ↦ yonedaEquiv z)
            (Category.comp_id (yoneda.map (openSubHom V W)))).trans
        (yonedaEquiv_yoneda_map (openSubHom V W))))).trans
    (toScheme_map_openSubHom ..)

/-- **The representability square of a represented morphism, read in schemes.** -/
theorem isPullback_representedChart_toScheme {R : BigFppfOver B S hS} (j : R ⟶ V)
    (P : SmallEtale B S hS (yoneda.obj V)) :
    IsPullback
      ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_yoneda_map B S hS j).snd P.1.hom))
      ((BigFppfOver.toScheme B S hS).map
        (yonedaEquiv ((relativelyRepresentable_yoneda_map B S hS j).fst P.1.hom)))
      ((BigFppfOver.toScheme B S hS).map (yonedaEquiv P.1.hom))
      ((BigFppfOver.toScheme B S hS).map j) :=
  (isPullback_representedChart_schemes B S hS j
    (relativelyRepresentable_yoneda_map B S hS j) P).map B.inclusion

/-- **At the chart cut out by a Zariski open of the representing scheme, the cartesian projection
is a fibre product of that open with `j`**, the leg to the chart being the open immersion
`W.ι`. -/
theorem isPullback_snd_openChart_selfChart {R : BigFppfOver B S hS} (j : R ⟶ V)
    (W : (chartScheme (selfChart B S hS V)).Opens) :
    IsPullback
      ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_yoneda_map B S hS j).snd
          (openChart B S hS (yoneda.obj V) (selfChart B S hS V) W).1.hom))
      ((BigFppfOver.toScheme B S hS).map
        (yonedaEquiv ((relativelyRepresentable_yoneda_map B S hS j).fst
          (openChart B S hS (yoneda.obj V) (selfChart B S hS V) W).1.hom)))
      W.ι ((BigFppfOver.toScheme B S hS).map j) :=
  toScheme_map_yonedaEquiv_openChart_selfChart B S hS V W ▸
    isPullback_representedChart_toScheme B S hS V j
      (openChart B S hS (yoneda.obj V) (selfChart B S hS V) W)

/-! ### The sections of the Zariski restriction of the kernel ideal sheaf -/

variable {R : BigFppfOver B S hS} (j : R ⟶ V)

/-- The sections over an étale chart `P` of `yoneda.obj V` of the kernel ideal sheaf of the
represented morphism are the kernel of the pullback of functions along the projection of `R ×_V P`
to `P`. -/
private theorem ker_structureSharp_representedSpaceMap (P : SmallEtale B S hS (yoneda.obj V)) :
    (kernelIdealSheaf B S hS (representedSpaceMap B S hS j)).obj (op P) =
      RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_yoneda_map B S hS j).snd P.1.hom)).op).hom := by
  rw [kernelIdealSheaf_obj]
  refine (ker_structureSharp_eq B S hS (representedSpaceMap B S hS j)
    (relativelyRepresentable_yoneda_map B S hS j) P).trans ?_
  exact congrArg RingHom.ker (chartPullbackRingHom_chartBaseChangeArrow B S hS
    (representedSpaceMap B S hS j) (relativelyRepresentable_yoneda_map B S hS j) P)

/-- **The ideal which a Zariski open `W` of the representing scheme inherits from the kernel
ideal sheaf of the represented morphism is the kernel of the ring map which `j` induces on
sections over `W`.** -/
theorem openChartIdeal_kernelIdealSheaf_selfChart
    (W : (chartScheme (selfChart B S hS V)).Opens) :
    openChartIdeal B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (kernelIdealSheaf B S hS (representedSpaceMap B S hS j))
        (selfChart B S hS V) W =
      RingHom.ker (((BigFppfOver.toScheme B S hS).map j).app W).hom := by
  let X : AlgebraicSpaces B S hS := ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
  have h := (chartSectionIdeal_openChartOfComparison B S hS X
    (kernelIdealSheaf B S hS (representedSpaceMap B S hS j)) (selfChart B S hS V) W).trans
      (ker_structureSharp_representedSpaceMap B S hS V j
        (openChart B S hS X.1 (selfChart B S hS V) W))
  refine Submodule.ext fun r ↦ (mem_openChartIdeal_iff_chartSectionsRingHom_mem B S hS X
    (kernelIdealSheaf B S hS (representedSpaceMap B S hS j)) (selfChart B S hS V) W r).trans ?_
  exact (iff_of_eq (congrArg (chartSectionsRingHom B S hS X (selfChart B S hS V) W r ∈ ·) h)).trans
    (mem_ker_Γ_map_iff_mem_ker_app_of_isPullback _ _ _ _
      (isPullback_snd_openChart_selfChart B S hS V j W) r _
      (chartSectionsRingHom_apply_eq_topIso_inv B S hS X (selfChart B S hS V) W r))

/-! ### The closed case, where the kernel ideal sheaf is a defining ideal sheaf -/

variable (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j))

/-- **The ideal which a Zariski open `W` of the representing scheme inherits from the defining
ideal sheaf of the closed subspace cut out by `j` is the kernel of the ring map which `j` induces
on sections over `W`.** -/
theorem openChartIdeal_closedSubspaceRange_selfChart
    (W : (chartScheme (selfChart B S hS V)).Opens) :
    openChartIdeal B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (definingIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
          (closedSubspaceRange B S hS j hj))
        (selfChart B S hS V) W =
      RingHom.ker (((BigFppfOver.toScheme B S hS).map j).app W).hom :=
  (congrArg (fun N : IdealSheaves B S hS (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V) ↦
        openChartIdeal B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ N
          (selfChart B S hS V) W)
      (kernelIdealSheaf_representedSpaceMap B S hS j hj)).symm.trans
    (openChartIdeal_kernelIdealSheaf_selfChart B S hS V j W)

/-- The ideal of sections over `W` of the Zariski restriction of the defining ideal sheaf of the
closed subspace cut out by `j` is the kernel of `j.app W`. -/
theorem chartZariskiIdealSheaf_selfChart_obj_eq_ker
    (W : (chartScheme (selfChart B S hS V)).Opens) :
    (chartZariskiIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
          (definingIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
            (closedSubspaceRange B S hS j hj))
          (selfChart B S hS V)).toSubmodule.obj (op W) =
      RingHom.ker (((BigFppfOver.toScheme B S hS).map j).app W).hom :=
  openChartIdeal_closedSubspaceRange_selfChart B S hS V j hj W

/-! ### The two ideal sheaves agree -/

/-- **The Zariski restriction of the defining ideal sheaf of the closed subspace cut out by `j` is
the ideal sheaf of the closed immersion of schemes underlying `j`**, as a sheaf of `𝒪_V`-modules. -/
noncomputable def chartZariskiIdealSheafSelfChartIsoIdealSheaf :
    (chartZariskiIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (definingIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
          (closedSubspaceRange B S hS j hj)) (selfChart B S hS V)).toSheafOfModules ≅
      DCAG.ClosedImmersion.idealSheaf
        ((BigFppfOver.toScheme B S hS).map j).toLRSHom.toShHom :=
  DCAG.Divisors.submoduleIsoIdealSheafOfKer _ _ fun W ↦
    (chartZariskiIdealSheaf_selfChart_obj_eq_ker B S hS V j hj W).symm

end Space

end AlgebraicGeometry

end
