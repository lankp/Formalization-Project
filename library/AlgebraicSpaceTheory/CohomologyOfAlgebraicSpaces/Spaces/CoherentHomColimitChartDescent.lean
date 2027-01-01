/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitChartDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartAlphaBaseCase
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartProdExponentRise

/-!
# Extension of a morphism from the complement of a closed subspace

Let `X` be a Noetherian algebraic space, `ℐ` a quasi-coherent sheaf of ideals, `U = X ∖ V(ℐ)`, `𝒢` a
coherent and `ℱ` a quasi-coherent module.  Every morphism `𝒢|_U ⟶ ℱ|_U` is the restriction of a
morphism `ℐⁿ𝒢 ⟶ ℱ` for some `n`.  It extends over a Noetherian affine chart `W` that covers `X`, and
after raising `n` the two pullbacks to `W ×_X W` agree, so that the extension descends.

## Main results

* `exists_homRestrict_eq`: this statement, the surjectivity in [Stacks, Tag 07UM].

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 03EM, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

universe w m v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : CategoryTheory.Sheaf J RingCat.{w}}

/-- Two morphisms of sheaves of modules agree on a section if they agree on its restrictions along a
covering sieve. -/
theorem val_app_eq_of_isSeparated {M N : _root_.SheafOfModules.{m} R} (a b : M ⟶ N) {W : Cᵒᵖ}
    (z : M.val.obj W) {T : Sieve W.unop} (hT : T ∈ J W.unop)
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ W.unop), T f →
      (a.val.app (op Y)).hom (M.val.map f.op z) =
        (b.val.app (op Y)).hom (M.val.map f.op z)) :
    (a.val.app W).hom z = (b.val.app W).hom z :=
  N.isSheaf.isSeparated _ _ hT _ _ fun _ f hf ↦
    (_root_.PresheafOfModules.naturality_apply a.val f.op z).symm.trans
      ((h f hf).trans (_root_.PresheafOfModules.naturality_apply b.val f.op z))

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### A surjective chart covers the final object, indexed by `Unit` -/

/-- A surjective étale chart covers the final object of the small étale site. -/
theorem coversTop_singleton_of_isSurjective (W : SmallEtale B S hS X.1)
    (hW : IsSurjective B S hS W.1.hom) :
    (SmallEtale.topology B S hS X.1).CoversTop (fun _ : Unit ↦ W) := by
  intro Z
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2 W hW Z)
  intro Y f hf
  obtain ⟨i, hi⟩ := hf
  exact ⟨(), hi⟩

/-! ### The charts of the open complement lying over a chart of `X` -/

variable (I : IdealSheaves B S hS X.1 X.2)

/-- The sieve on a chart of `U = X ∖ V(ℐ)` of the arrows whose source maps to a given chart `W` of
`X`. -/
def overChartSieve (W : SmallEtale B S hS X.1)
    (P : SmallEtale B S hS (idealComplement B S hS X I).1) : Sieve P where
  arrows Q _ := Nonempty (pc B S hS X I Q ⟶ W)
  downward_closed := fun hf g ↦ hf.elim fun t ↦ ⟨pcMap B S hS X I g ≫ t⟩

/-- The charts of `U = X ∖ V(ℐ)` lying over a surjective chart `W` of `X` cover every chart of `U`.
-/
theorem overChartSieve_mem_topology (W : SmallEtale B S hS X.1)
    (hW : IsSurjective B S hS W.1.hom)
    (P : SmallEtale B S hS (idealComplement B S hS X I).1) :
    overChartSieve B S hS X I W P ∈
      SmallEtale.topology B S hS (idealComplement B S hS X I).1 P := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro x
  obtain ⟨T, g, hg, hx⟩ := (SmallEtale.mem_topology_iff_exists_mem_range B S hS X.1
      (Sieve.ofObjects (fun _ : PUnit.{u + 2} ↦ W) (pc B S hS X I P))).1
    (SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2 W hW (pc B S hS X I P)) x
  obtain ⟨Q, rfl⟩ := exists_pc_eq B S hS X I g
  obtain ⟨l, hl⟩ := exists_pcMap_eq B S hS X I g
  refine ⟨Q, l, hg.elim fun _ ht ↦ ht, ?_⟩
  exact (congrArg (fun m : pc B S hS X I Q ⟶ pc B S hS X I P ↦
    Set.range ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS X.1).map m))) hl).ge hx

/-! ### The extension is the transport of `θ` over the charts lying over `W` -/

variable (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (G F : Modules.{u, u} B S hS X.1 X.2)
    (θ : (restrictToIdealComplement B S hS X I).obj G ⟶
      (restrictToIdealComplement B S hS X I).obj F) (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G)

include hIc hNo hIq hFq hG

/-- If the restriction of `ℐⁿ𝒢 ⟶ ℱ` to the slice at `W` is given by `θ`, then so are its components
over the charts of `U` that map to `W`. -/
theorem val_app_eq_homOnChart_of_restrFun_map_eq (W : SmallEtale B S hS X.1) (n : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc W) n (chartPush B S hS X G W) ⟶
      chartPush B S hS X F W)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc W)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc W)) φ =
      chartThetaOver B S hS X I hIc G F θ W)
    (Ψ : idealPowModule I n G ⟶ F)
    (hΨ : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) W).map Ψ.val =
      (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG W n φ).val)
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} (h : pc B S hS X I P ⟶ W)
    (z : (idealPowModule I n G).val.obj (op (pc B S hS X I P))) :
    (Ψ.val.app (op (pc B S hS X I P))).hom z =
      (homOnChart B S hS X I G F θ (rfl : pc B S hS X I P = pc B S hS X I P)).hom
        (((idealPowModuleι I n G).val.app (op (pc B S hS X I P))).hom z) :=
  (congrArg
        (fun m : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) W).obj
              (idealPowModule I n G).val ⟶
            (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) W).obj F.val =>
          (m.app (op (Over.mk h))).hom z) hΨ).trans
    (chartAlphaSheaf_val_app_eq_homOnChart_of_homRestrict B S hS X I hIc G F θ hNo hIq hFq
      hG W n φ hφ rfl h z)

/-- If the restriction of `ℐⁿ𝒢 ⟶ ℱ` to the slice at a surjective chart is given by `θ`, then its
restriction to `U` is `(ℐⁿ𝒢)|_U ≅ 𝒢|_U` followed by `θ`. -/
theorem map_eq_idealPowRestrictIso_hom_comp (W : SmallEtale B S hS X.1)
    (hW : IsSurjective B S hS W.1.hom) (n : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc W) n (chartPush B S hS X G W) ⟶
      chartPush B S hS X F W)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc W)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc W)) φ =
      chartThetaOver B S hS X I hIc G F θ W)
    (Ψ : idealPowModule I n G ⟶ F)
    (hΨ : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) W).map Ψ.val =
      (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG W n φ).val) :
    (restrictToIdealComplement B S hS X I).map Ψ =
      (idealPowRestrictIso B S hS X I n G).hom ≫ θ := by
  refine DCAG.SheafOfModules.hom_ext_val_app_apply fun Z z ↦ ?_
  refine DCAG.SheafOfModules.val_app_eq_of_isSeparated _ _ z
    (overChartSieve_mem_topology B S hS X I W hW Z.unop) fun Y f hf ↦ ?_
  obtain ⟨t⟩ := hf
  refine Eq.trans (val_app_eq_homOnChart_of_restrFun_map_eq B S hS X I hIc G F θ hNo hIq hFq
    hG W n φ hφ Ψ hΨ t _) ?_
  refine Eq.trans (congrArg
    (fun m : G.val.obj (op (pc B S hS X I Y)) ⟶ F.val.obj (op (pc B S hS X I Y)) ↦
      m.hom (((idealPowModuleι I n G).val.app (op (pc B S hS X I Y))).hom
        (((restrictToIdealComplement B S hS X I).obj
          (idealPowModule I n G)).val.map f.op z)))
    (homOnChart_rfl B S hS X I G F θ Y)) ?_
  exact (DCAG.SheafOfModules.comp_val_app_hom_apply
    (idealPowRestrictIso B S hS X I n G).hom θ (op Y) _).symm

/-! ### Surjectivity -/

/-- The extension of `θ : 𝒢|_U ⟶ ℱ|_U` to some `ℐⁿ𝒢`, given a surjective chart `W` such that the
schemes of `W` and `W ⨯ W` are Noetherian. -/
theorem exists_homRestrict_eq_of_chart (W : SmallEtale B S hS X.1)
    (hW : IsSurjective B S hS W.1.hom)
    (hWno : _root_.AlgebraicGeometry.IsNoetherian (chartScheme W))
    (hWPno : _root_.AlgebraicGeometry.IsNoetherian
      (chartScheme (W ⨯ W : SmallEtale B S hS X.1))) :
    ∃ (n : ℕ) (Ψ : idealPowModule I n G ⟶ F), homRestrict B S hS X I Ψ = θ := by
  obtain ⟨k, φ, hφ⟩ := exists_homRestrict_eq_chartThetaOver B S hS X I hIc G F θ hFq hG W hWno
  obtain ⟨n, φ', hφ', hpq⟩ := exists_homRestr_prod_eq B S hS X I hIc G F hNo hIq hFq hG W θ
    hWPno k φ hφ
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_hom_of_single_chart_prod B S hS X.1 X.2
    (idealPowModule I n G).val F.val F.isSheaf W
    (coversTop_singleton_of_isSurjective B S hS X W hW)
    (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG W n φ').val hpq
  obtain ⟨Ψ, hΨval⟩ : ∃ Ψ : idealPowModule I n G ⟶ F, Ψ.val = Φ := ⟨⟨Φ⟩, rfl⟩
  have hΨ : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) W).map Ψ.val =
      (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG W n φ').val :=
    (congrArg (fun m : (idealPowModule I n G).val ⟶ F.val ↦
      (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) W).map m) hΨval).trans hΦ
  refine ⟨n, Ψ, ?_⟩
  refine Eq.trans (congrArg
    (fun m : (restrictToIdealComplement B S hS X I).obj (idealPowModule I n G) ⟶
        (restrictToIdealComplement B S hS X I).obj F =>
      (idealPowRestrictIso B S hS X I n G).inv ≫ m)
    (map_eq_idealPowRestrictIso_hom_comp B S hS X I hIc G F θ hNo hIq hFq hG W hW n φ' hφ'
      Ψ hΨ)) ?_
  exact Iso.inv_hom_id_assoc (idealPowRestrictIso B S hS X I n G) θ

/-- Every morphism `𝒢|_U ⟶ ℱ|_U` is the restriction to `U = X ∖ V(ℐ)` of a morphism `ℐⁿ𝒢 ⟶ ℱ` for
some `n`. -/
@[stacks 07UM "surjectivity"]
theorem exists_homRestrict_eq :
    ∃ (n : ℕ) (Ψ : idealPowModule I n G ⟶ F), homRestrict B S hS X I Ψ = θ := by
  obtain ⟨W, hWaff, hWsurj, -, hWPno, -⟩ :=
    exists_surjective_isNoetherianAffineChart_isNoetherian_prod_isCoherent_chartSchemeModule
      B S hS X G hNo hG
  exact exists_homRestrict_eq_of_chart B S hS X I hIc G F θ hNo hIq hFq hG W hWsurj
    (isNoetherian_chartScheme_of_isNoetherianAffineChart B S hS X W hWaff) hWPno

end AlgebraicGeometry.Space

end
