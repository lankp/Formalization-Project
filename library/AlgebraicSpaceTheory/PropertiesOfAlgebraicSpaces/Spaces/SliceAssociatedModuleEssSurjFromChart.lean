/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SliceAssociatedModuleEssSurjFromChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromCech
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCechVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleHomEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleSheafCondition

/-!
# Quasi-coherent modules on the slice at an affine chart

Let `X` be an algebraic space over `S` and let `W` be an étale chart of `X` whose scheme `T` is
affine. The restriction of a quasi-coherent `𝒪_X`-module to the slice of the small étale site at `W`
is the module `Mᵃ`, `V ↦ Γ(V, h^*M)` for `h : V ⟶ T`, of a quasi-coherent `𝒪_T`-module `M`. Hence
the higher Čech cohomology of the module vanishes on finite affine coverings of `W`, and an
epimorphism with quasi-coherent kernel is surjective on the sections over `W`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModulePresheafIso'`: on the small étale site of a scheme,
  the presheaf of abelian groups of the associated module is that of the pullback sections.

## Main results

* `AlgebraicGeometry.Space.chartModuleReindex_sliceAssociatedModule`: the module `Mᵃ` on the slice
  is the one on the small étale site of `T`.
* `AlgebraicGeometry.Space.exists_sliceAssociatedModule_iso_of_isQuasicoherentOnSite`: essential
  surjectivity of `M ↦ Mᵃ`.
* `AlgebraicGeometry.Space.isZero_cechCohomology_of_isQuasicoherentOnSite`: the vanishing.
* `AlgebraicGeometry.Space.surjective_val_app_of_epi_of_kernel_isCartesian`: surjectivity on the
  sections over affine charts.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v' u' w m

namespace DCAG.SheafOfModules

/-- Two sheaves of modules with the same presheaf of modules are equal. -/
theorem eq_of_val_eq {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {M N : _root_.SheafOfModules.{m} R} (h : M.val = N.val) :
    M = N := by
  obtain ⟨Mv, hMv⟩ := M
  obtain ⟨Nv, hNv⟩ := N
  cases h
  rfl

end DCAG.SheafOfModules

namespace DCAG.Sites

open _root_.AlgebraicGeometry

variable (T : Scheme.{u}) (G : T.Modules) [G.IsQuasicoherent]
    {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over T)
    {C' : Type (u + 1)} [Category.{u} C'] (v : C' ⥤ C)

omit [G.IsQuasicoherent] in
/-- The restriction of the presheaf of modules `Gᵃ` along a functor `v` is `Gᵃ` formed with the
composite of `v` and the functor to the schemes over `T`. -/
theorem pushforward_associatedModulePresheaf :
    (PresheafOfModules.pushforward.{u}
        (𝟙 (v.op ⋙ structurePresheaf T toOver))).obj
        (associatedModulePresheaf T G toOver) =
      associatedModulePresheaf T G (v ⋙ toOver) :=
  rfl

omit [G.IsQuasicoherent] in
/-- Equal functors to the schemes over `T` give the same presheaf of modules `Gᵃ`. -/
theorem associatedModulePresheaf_heq_of_eq {w w' : C' ⥤ Over T} (hw : w = w') :
    HEq (associatedModulePresheaf T G w) (associatedModulePresheaf T G w') := by
  subst hw
  rfl

end DCAG.Sites

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : S.Modules) [F.IsQuasicoherent]

/-- The presheaf of abelian groups of `Fᵃ` on the small étale site of `S` is the presheaf
`V ↦ Γ(V, h^*F)` of pullback sections, for `h : V ⟶ S` étale. -/
def associatedModulePresheafIso' :
    ((associatedModule B S hS).obj F).val.presheaf ≅
      DCAG.Sites.associatedPresheaf S F (toOver B S hS) :=
  (sheafToPresheaf (topology B S hS) AddCommGrpCat.{u}).mapIso
    ((SheafOfModules.toSheaf (structureSheaf B S hS)).mapIso
      (associatedModuleIsoSectionsSheaf B S hS F))

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (W : SmallEtale B S hS X.1)

/-- The two functors from the small étale site of a chart to the schemes over its scheme are equal:
the one through the slice, and the one through the small étale site of the scheme. -/
theorem chartLocalization_comp_sliceToOver :
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 W).functor ⋙
      SmallEtale.sliceToOver B S hS X.1 W =
    (representedSmallEtaleEquivalence B S hS ((SmallEtale.toOver B S hS X.1).obj W)).functor ⋙
      _root_.AlgebraicGeometry.SmallEtale.toOver (associatedBigEtaleSite B) (chartScheme W)
        ((SmallEtale.toOver B S hS X.1).obj W).left.property :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- The presheaf of modules of a module on the slice at a chart, read on the small étale site of the
chart, is the restriction along the comparison functor. -/
theorem chartModuleReindexEquivalence_functor_obj_val
    (Q : SheafOfModules.{u} ((structureRingSheaf B S hS X).over W)) :
    ((chartModuleReindexEquivalence B S hS X W).functor.obj Q).val =
      (PresheafOfModules.pushforward.{u}
        (𝟙 ((SmallEtale.chartLocalizationEquivalence B S hS X.1 W).functor.op ⋙
          DCAG.Sites.structurePresheaf (chartScheme W)
            (SmallEtale.sliceToOver B S hS X.1 W)))).obj Q.val :=
  rfl

/-- The presheaf of modules of a module on the small étale site of a scheme, read on that of the
algebraic space it represents, is the restriction along the comparison functor. -/
theorem representedSmallEtaleModuleEquivalence_functor_obj_val
    (U : BigFppfOver B S hS)
    (P : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :
    ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj P).val =
      (PresheafOfModules.pushforward.{u}
        (𝟙 ((representedSmallEtaleEquivalence B S hS U).functor.op ⋙
          DCAG.Sites.structurePresheaf ((BigFppfOver.toScheme B S hS).obj U)
            (_root_.AlgebraicGeometry.SmallEtale.toOver (associatedBigEtaleSite B)
              ((BigFppfOver.toScheme B S hS).obj U) U.left.property)))).obj P.val :=
  rfl

/-- On the small étale site of the chart `W`, the module `Gᵃ` of the slice at `W` is the module `Gᵃ`
of the small étale site of the scheme of `W`. -/
theorem chartModuleReindex_sliceAssociatedModule (G : (chartScheme W).Modules)
    [G.IsQuasicoherent] :
    (chartModuleReindexEquivalence B S hS X W).functor.obj
        (SmallEtale.sliceAssociatedModule B S hS X.1 X.2 W G
          (SmallEtale.isSheaf_sliceAssociatedPresheaf_of_isQuasicoherent B S hS X.1 W G)) =
      (representedSmallEtaleModuleEquivalence B S hS
          ((SmallEtale.toOver B S hS X.1).obj W)).functor.obj
        (_root_.AlgebraicGeometry.SmallEtale.associatedSectionsSheaf (associatedBigEtaleSite B)
          (chartScheme W) ((SmallEtale.toOver B S hS X.1).obj W).left.property G) := by
  refine DCAG.SheafOfModules.eq_of_val_eq
    ((chartModuleReindexEquivalence_functor_obj_val B S hS X W
        (SmallEtale.sliceAssociatedModule B S hS X.1 X.2 W G
          (SmallEtale.isSheaf_sliceAssociatedPresheaf_of_isQuasicoherent B S hS X.1 W G))).trans
      ((DCAG.Sites.pushforward_associatedModulePresheaf (chartScheme W) G
        (SmallEtale.sliceToOver B S hS X.1 W)
        (SmallEtale.chartLocalizationEquivalence B S hS X.1 W).functor).trans
      ((eq_of_heq (DCAG.Sites.associatedModulePresheaf_heq_of_eq (chartScheme W) G
        (chartLocalization_comp_sliceToOver B S hS X W))).trans
      ((DCAG.Sites.pushforward_associatedModulePresheaf (chartScheme W) G
        (_root_.AlgebraicGeometry.SmallEtale.toOver (associatedBigEtaleSite B) (chartScheme W)
          ((SmallEtale.toOver B S hS X.1).obj W).left.property)
        (representedSmallEtaleEquivalence B S hS
          ((SmallEtale.toOver B S hS X.1).obj W)).functor).symm.trans
      (representedSmallEtaleModuleEquivalence_functor_obj_val B S hS _
        (_root_.AlgebraicGeometry.SmallEtale.associatedSectionsSheaf (associatedBigEtaleSite B)
          (chartScheme W) ((SmallEtale.toOver B S hS X.1).obj W).left.property G)).symm))))

/-- The restriction of a quasi-coherent `𝒪_X`-module to the slice at an affine étale chart is
isomorphic to the module `Mᵃ` of a quasi-coherent module `M` on the scheme of the chart.  This is
the essential surjectivity in Stacks 03DX (2), on the slice. -/
theorem exists_sliceAssociatedModule_iso_of_isQuasicoherentOnSite
    (K : Modules.{u, u} B S hS X.1 X.2) (hK : K.IsQuasicoherentOnSite)
    (hW : IsAffine (chartScheme W)) :
    ∃ (M : (chartScheme W).Modules) (_ : M.IsQuasicoherent)
      (hM : Presheaf.IsSheaf ((SmallEtale.topology B S hS X.1).over W)
        (DCAG.Sites.associatedPresheaf (chartScheme W) M
          (SmallEtale.sliceToOver B S hS X.1 W))),
      Nonempty (SmallEtale.sliceModule B S hS X.1 X.2 W K ≅
        SmallEtale.sliceAssociatedModule B S hS X.1 X.2 W M hM) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isQuasicoherent_iso_over_of_isAffine B S hS X K hK W hW
  have := hG
  refine ⟨G, hG, SmallEtale.isSheaf_sliceAssociatedPresheaf_of_isQuasicoherent B S hS X.1 W G,
    ⟨((chartModuleReindexEquivalence B S hS X W).fullyFaithfulFunctor.preimageIso ?_).symm⟩⟩
  exact eqToIso (chartModuleReindex_sliceAssociatedModule B S hS X W G) ≪≫
    (representedSmallEtaleModuleEquivalence B S hS
        ((SmallEtale.toOver B S hS X.1).obj W)).functor.mapIso
      (_root_.AlgebraicGeometry.SmallEtale.associatedModuleIsoSectionsSheaf
        (associatedBigEtaleSite B) (chartScheme W)
        ((SmallEtale.toOver B S hS X.1).obj W).left.property G).symm ≪≫ e

/-- Let `K` be a quasi-coherent `𝒪_F`-module and let `W` be an affine étale chart of `F`.  The Čech
cohomology of `K` in positive degrees vanishes for every finite covering family of `W` by affine
charts.  This is the vanishing in Stacks 03FJ on the small étale site of `F`. -/
theorem isZero_cechCohomology_of_isQuasicoherentOnSite
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    (K : Modules.{u, u} B S hS F hF)
    (hK : K.IsQuasicoherentOnSite) (W : SmallEtale B S hS F)
    [IsAffine (chartScheme W)] (E : PreZeroHypercover.{u} W) (hfin : Finite E.I₀)
    (haff : ∀ i, IsAffine (chartScheme (E.X i)))
    (hcov : E.sieve₀ ∈ SmallEtale.topology B S hS F W)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀),
      HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    (p : ℕ) (hp : 0 < p) :
    IsZero (DCAG.CechSite.cechCohomology E
      ((sheafToPresheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}).obj
        ((SheafOfModules.toSheaf
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj K))
      p) :=
  SmallEtale.isZero_cechCohomology_succ_of_essSurj_at B S hS F W ‹_› E hfin haff hcov K
    (exists_sliceAssociatedModule_iso_of_isQuasicoherentOnSite B S hS ⟨F, hF⟩ W K hK ‹_›) p hp

/-- An epimorphism of `𝒪_X`-modules whose kernel is cartesian on affine charts is surjective on the
sections over every affine étale chart.  This is Stacks 03DW for the first cohomology, on the small
étale site of `X`. -/
theorem surjective_val_app_of_epi_of_kernel_isCartesian
    {P Q : Modules.{u, u} B S hS X.1 X.2} (q : P ⟶ Q) (hq : Epi q)
    (hk : IsCartesianOnAffineCharts (CategoryTheory.Limits.kernel q))
    (V : SmallEtale B S hS X.1)
    (hV : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    Function.Surjective (q.val.app (op V)) :=
  surjective_val_app_of_epi_of_kernel_isCartesian_univ (hF := X.2)
    (fun K hK W hW E hfin haff hcov ↦
      have : IsAffine (chartScheme W) := hW
      have : HasFiniteLimits (Over W) := hasFiniteLimits_of_hasTerminal_and_pullbacks
      isZero_cechCohomology_of_isQuasicoherentOnSite K
        (isQuasicoherentOnSite_of_isCartesianOnAffineCharts K hK) W E hfin haff hcov 1
        Nat.one_pos) q hq hk V hV

end AlgebraicGeometry.Space

end
